// Enclose the Euler-Gompertz constant using one row of positive integers.
// Usage: hull_bracket [row [binary_digits]]. Standard output is D, L, U.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    try {
        const int row = argc > 1 ? std::stoi(argv[1]) : 20000;
        const int bits = argc > 2 ? std::stoi(argv[2]) : 5000;
        if (argc > 3 || row < 2 || bits < 1)
            throw std::invalid_argument("expected a row >= 2 and positive precision");
        std::vector<mpz_class> a(row), b(row);
        a[0] = a[1] = b[1] = 1;
        b[0] = 2;
        for (int n = 3; n <= row; ++n) {
            a[n-1] = a[0];
            b[n-1] = b[0];
            for (int k = n-2; k >= 0; --k) {
                a[k] += a[k+1];
                b[k] += b[k+1];
            }
        }
        mpz_class scale = mpz_class(1) << bits;
        mpz_class lower = scale, upper = 0, numerator, q;
        for (int k = 0; k < row; ++k) {
            mpz_mul_2exp(numerator.get_mpz_t(), a[k].get_mpz_t(), bits);
            mpz_fdiv_q(q.get_mpz_t(), numerator.get_mpz_t(), b[k].get_mpz_t());
            lower = std::min(lower, q);
            mpz_cdiv_q(q.get_mpz_t(), numerator.get_mpz_t(), b[k].get_mpz_t());
            upper = std::max(upper, q);
        }
        std::cout << scale << '\n' << lower << '\n' << upper << '\n';
        std::cerr << "row " << row << ", width numerator " << upper - lower
                  << " over 2^" << bits << '\n';
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
