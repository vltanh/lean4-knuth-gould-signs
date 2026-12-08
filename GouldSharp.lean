import GouldInterlace
import GouldMixed

/-! # A sharp height crossing for the critical Gould row

The finite arithmetic uses natural numbers. The certified row 27 encloses the
critical parameter tightly enough to decide four comparisons in row 18. -/

namespace KnuthGould
namespace Sharp

private def cells (a b : Nat) : Nat → List Nat
  | 0 => [a,b]
  | n+1 =>
    let p := cells a b n
    p.scanl (·+·) (p[n+1]?.getD 0)


private def more (start : Nat) (p : List Nat) : Nat → List Nat
  | 0 => p
  | d+1 =>
    let xs := more start p d
    xs.scanl (·+·) (xs[start+d+1]?.getD 0)

private theorem cells_more (a b n d : Nat) :
    cells a b (n+d) = more n (cells a b n) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (cells a b (n+d)).scanl _ _ = (more n (cells a b n) d).scanl _ _
    rw [ih]

-- Intermediate exact values keep kernel reduction bounded to at most five updates.
private theorem a4 : cells 1 1 4 =
    [31,40,52,68,90,121] := by
  rw [cells_more 1 1 0 4] <;> rfl

private theorem a8 : cells 1 1 8 =
    [12611,15080,18072,21708,26140,31560,38212,46408,56550,69161] := by
  rw [cells_more 1 1 4 4, a4] <;> rfl

private theorem a12 : cells 1 1 12 =
    [16485691,18998460,21915892,25307148,29254000,33853300,39219972,45490648,52828100,61426660,71518872,83383688,97356610,113842301] := by
  rw [cells_more 1 1 8 4, a8] <;> rfl

private theorem a16 : cells 1 1 16 =
    [49416246911,55666052040,62740580812,70753675528,79835664180,90135873220,101825544992,115101228988,130188728700,147347700920,166877022412,189121060588,214477010960,243403495700,276430655852,314172016148,357338457930,406754704841] := by
  rw [cells_more 1 1 12 4, a12] <;> rfl

private theorem a20 : cells 1 1 20 =
    [283187362333331,314032927650520,348356833393272,386565834266428,429116101221740,476519471263000,529350521974812,588254584617308,653956826114800,727272549264820,809118882409892,900528055121528,1002662485699940,1116831940146260,1244513061484032,1387371613797388,1547287838181420,1726385379226920,1927064312180532,2152038884305048,2404380681321190,2687568043654521] := by
  rw [cells_more 1 1 16 4, a16] <;> rfl

private theorem a25 : cells 1 1 25 =
    [29597462953222132541,32363674062725449992,35395831567632577732,38720265400176798984,42365993060635051492,46365002804690260852,50752567676358991032,55567593864824837644,60853007270272694372,66656182619989974712,73029419987837874972,80030474144773349084,87723142813433725912,96177920624962824052,105472726391560216652,115693712225363641304,126936164066504121572,139305504345591666932,152918408815655419032,167904051065205135724,184405489889844988452,202581216580111743672,222606881306853989772,244677220185544317604,269008207315163625532,295839459158882440622,325436922112104573163] := by
  rw [cells_more 1 1 20 5, a20] <;> rfl

private theorem b4 : cells 1 2 4 =
    [52,67,87,114,151,203] := by
  rw [cells_more 1 2 0 4] <;> rfl

private theorem b8 : cells 1 2 8 =
    [21147,25287,30304,36401,43833,52922,64077,77821,94828,115975] := by
  rw [cells_more 1 2 4 4, b4] <;> rfl

private theorem b12 : cells 1 2 12 =
    [27644437,31858034,36750201,42436913,49055292,56767747,65766991,76282138,88586135,103004851,119928232,139824045,163254885,190899322] := by
  rw [cells_more 1 2 8 4, b8] <;> rfl

private theorem b16 : cells 1 2 16 =
    [82864869804,93345011951,105208112643,118645071202,133874431387,151146594991,170748714008,193010377345,218310229201,247083681522,279831913245,317132385445,359651145332,408157244967,463539664643,526827208698,599211936355,682076806159] := by
  rw [cells_more 1 2 12 4, b12] <;> rfl

private theorem b20 : cells 1 2 20 =
    [474869816156751,526593974392123,584150874832552,648222594284197,719574074423021,799063601936938,887654671626505,986429423363481,1096603871451012,1219545176787235,1356791248984295,1510073008031682,1681339684148087,1872787591233723,2086892875102048,2326448813951965,2594608337127709,2894932531218482,3231446022478129,3608700264369193,4031845922290572,4506715738447323] := by
  rw [cells_more 1 2 16 4, b16] <;> rfl

private theorem b25 : cells 1 2 25 =
    [49631246523618756274,54269836855848755627,59354386057373560269,64929046134048254546,71042475807466370127,77748315384776042755,85105713352654404370,93179910528182415661,102042888281439150263,111774088109576217778,122461210700419700713,134201103587141780985,147100747577684103402,161278353358629226675,176864581040377410653,194003896948395600618,212856083696225458967,233597921525167513299,256425061091872390138,281554110361215916981,309224961055113074263,339703383260855123066,373283920363640823601,410293120492598913337,451093145221052476194,496085801412441233115,545717047936059989389] := by
  rw [cells_more 1 2 20 5, b20] <;> rfl

private def entry (a b n k : Nat) : Nat := (cells a b n)[k]?.getD 0

private theorem cells_len (a b n : Nat) : (cells a b n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cells, ih, Nat.add_assoc]

private theorem entry_succ (a b n k : Nat) (hk : k < n+2) :
    entry a b (n+1) (k+1) = entry a b (n+1) k + entry a b n k := by
  let p := cells a b n
  let q := cells a b (n+1)
  have pk : k < p.length := by dsimp [p]; rw [cells_len]; exact hk
  have qk : k < q.length := by dsimp [q]; rw [cells_len]; omega
  change q[k+1]?.getD 0 = q[k]?.getD 0 + p[k]?.getD 0
  have he : q[k+1]? = q[k]?.bind fun x => p[k]?.map fun y => x+y :=
    List.getElem?_succ_scanl
  rw [he, List.getElem?_pos q k qk, List.getElem?_pos p k pk] <;> rfl

private theorem entry_cast (a b n k : Nat) (hk : k ≤ n+1) :
    (entry a b n k : ℝ) = GouldThreshold.triangle a b n k := by
  induction n generalizing k with
  | zero =>
      have cases : k = 0 ∨ k = 1 := by omega
      rcases cases with rfl | rfl <;> simp [entry, cells, GouldThreshold.triangle]
  | succ n ih =>
    induction k with
    | zero =>
      change ((cells a b (n+1))[0]?.getD 0 : ℝ) = GouldThreshold.triangle a b n (n+1)
      simpa only [cells, List.getElem?_scanl_zero, Option.getD_some] using ih (n+1) le_rfl
    | succ k ihk =>
      rw [entry_succ a b n k (by omega), Nat.cast_add, ihk (by omega), ih k (by omega)]
      rfl

private def scale : Nat := 100000000000
private def lo : Nat := 59634736232
private def hi : Nat := 59634736233

-- All 27 pairs of cross-products are checked in the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem integer_enclosure : ∀ i : Fin 27,
    lo * entry 1 2 25 i ≤ scale * entry 1 1 25 i ∧
    scale * entry 1 1 25 i ≤ hi * entry 1 2 25 i := by
  simp only [entry, a25, b25]
  decide +kernel

theorem critical_enclosure :
    (59634736232 : ℝ)/100000000000 ≤ GouldThreshold.critical ∧
    GouldThreshold.critical ≤ 59634736233/100000000000 := by
  apply GouldThreshold.enclosure (m := 25)
  intro k hk
  obtain ⟨hl,hu⟩ := integer_enclosure ⟨k,by omega⟩
  have l : (59634736232:ℝ) * (entry 1 2 25 k : ℝ) ≤
      100000000000 * (entry 1 1 25 k : ℝ) := by exact_mod_cast hl
  have u : (100000000000:ℝ) * (entry 1 1 25 k : ℝ) ≤
      59634736233 * (entry 1 2 25 k : ℝ) := by exact_mod_cast hu
  rw [entry_cast 1 1 25 k hk, entry_cast 1 2 25 k hk] at l u
  change _ ≤ GouldThreshold.A 25 k / GouldThreshold.B 25 k ∧
    GouldThreshold.A 25 k / GouldThreshold.B 25 k ≤ _
  constructor
  · apply (le_div_iff₀ (GouldThreshold.denom_pos _ _)).mpr
    linarith
  · apply (div_le_iff₀ (GouldThreshold.denom_pos _ _)).mpr
    linarith

private theorem residual_entry (t : ℝ) (k j : Nat) (hj : j ≤ 17) (h : 17-j = k) :
    residual t 16 k = entry 1 1 16 j - t * entry 1 2 16 j := by
  rw [← h, residual, gould, bell, rows_reflect 1 1 16 j hj, rows_reflect 1 2 16 j hj,
    entry_cast 1 1 16 j hj, entry_cast 1 2 16 j hj] <;> norm_num

private def witness : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 16
  | _ => 17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem witness_entries :
    entry 1 1 16 17 = 406754704841 ∧ entry 1 2 16 17 = 682076806159 ∧
    entry 1 1 16 16 = 357338457930 ∧ entry 1 2 16 16 = 599211936355 ∧
    entry 1 1 16 1 = 55666052040 ∧ entry 1 2 16 1 = 93345011951 ∧
    entry 1 1 16 0 = 49416246911 ∧ entry 1 2 16 0 = 82864869804 := by
  simp only [entry, a16, b16]
  decide +kernel

/-- At height 375 on printed row 18, columns 1, 2, 17, 18 have signs +, −, +, −. -/
theorem critical_three_crossings :
    Crosses 18 3 (fun k => residual GouldThreshold.critical 16 k - 375) := by
  obtain ⟨lo',hi'⟩ := critical_enclosure
  obtain ⟨a,b,c,d,e,f,g,h⟩ := witness_entries
  refine ⟨witness, fun i => i % 2 == 0, ?_, ?_⟩
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      change 0 < residual _ 16 0 - 375
      rw [residual_entry _ 0 17 (by decide) (by decide),a,b]
      push_cast; linarith
    · refine ⟨by decide, ?_⟩
      change residual _ 16 1 - 375 < 0
      rw [residual_entry _ 1 16 (by decide) (by decide),c,d]
      push_cast; linarith
    · refine ⟨by decide, ?_⟩
      change 0 < residual _ 16 16 - 375
      rw [residual_entry _ 16 1 (by decide) (by decide),e,f]
      push_cast; linarith
    · refine ⟨by decide, ?_⟩
      change residual _ 16 17 - 375 < 0
      rw [residual_entry _ 17 0 (by decide) (by decide),g,h]
      push_cast; linarith
  · intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl | rfl | rfl <;> decide

end Sharp
end KnuthGould
