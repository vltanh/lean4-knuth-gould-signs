// Enclose the first printed column with dyadic intervals and a shared row scale.
// Read D,L,U from standard input with L/D <= delta <= U/D. Emit one sign per row.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    try {
        if (argc != 3) throw std::invalid_argument("usage: certify_column rows retained_bits < delta_interval.txt");
        const int rows = std::stoi(argv[1]), precision = std::stoi(argv[2]);
        if (rows < 1 || precision < 1) throw std::invalid_argument("rows and retained_bits must be positive");
        mpz_class denominator, lower_delta, upper_delta;
        if (!(std::cin >> denominator >> lower_delta >> upper_delta) ||
            !(0 < lower_delta && lower_delta <= upper_delta && upper_delta < denominator))
            throw std::invalid_argument("expected D, L, U with 0 < L <= U < D");
        std::vector<mpz_class> lower(rows), upper(rows);
        lower[0] = -upper_delta;
        upper[0] = -lower_delta;
        for (int n = 1; n <= rows; ++n) {
            if (n == 2) {
                lower[1] = denominator - upper_delta;
                upper[1] = denominator - lower_delta;
            } else if (n > 2) {
                lower[n-1] = lower[0];
                upper[n-1] = upper[0];
            }
            for (int k = n-2; k >= 0; --k) {
                lower[k] += lower[k+1];
                upper[k] += upper[k+1];
            }
            const int sign = lower[0] > 0 ? 1 : upper[0] < 0 ? -1 : 0;
            if (sign == 0) throw std::runtime_error("increase precision or tighten the input enclosure at row " + std::to_string(n));
            std::cout << (sign == 1 ? '+' : '-') << '\n';
            // From row 2 the recurrence uses only additions. Scale every cell
            // together, rounding lower endpoints down and upper endpoints up.
            const auto bits = mpz_sizeinbase(upper[0].get_mpz_t(), 2);
            if (n >= 2 && bits > static_cast<unsigned>(precision) + 512u) {
                const auto shift = bits - precision;
                for (int k = 0; k < n; ++k) {
                    mpz_fdiv_q_2exp(lower[k].get_mpz_t(), lower[k].get_mpz_t(), shift);
                    mpz_cdiv_q_2exp(upper[k].get_mpz_t(), upper[k].get_mpz_t(), shift);
                }
            }
        }
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
