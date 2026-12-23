import Curvature.Recovery.Order.EllipticCommutator
import Curvature.Recovery.Order.EllipticSource
import Curvature.Recovery.Order.PotentialEquation
import Curvature.Recovery.Order.SpatialColumns

/-!
# The products bounding the Laplacian of the remainder

For `st:fd175-1:remainder-elliptic`. On the leaves of all data with fixed parameters,
`|Δd^jP|` is bounded by the sums of `|d^rL| |d^sZ|` with `r+s = j` and of `|d^rL| |d^sH| |d^tH|`
with `r+s+t = j`. The orders are those of the ordered product rule and of the word commutator.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery.SpatialLeaf

open DivCurl (arrayNorm arrayNorm_nonneg)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated)

variable {Λ : SpatialConstants} {m : ℕ} {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ'']

/-! ### Lengths of jets -/

section Jets

variable {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ' → ℝ}
  {W : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ'' → ℝ}

/-- `|d^iU|` at the points of the leaves. -/
def jetLength (i : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ) :
    (Σ x : SpatialLeaf Λ m, x.leaf) → ℝ≥0∞ := length fun x => jet x.C i (U x)

theorem jetLength_eq (i : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ) (x : SpatialLeaf Λ m)
    (y : x.leaf) : jetLength i U ⟨x,y⟩ = ENNReal.ofReal (arrayNorm (jet x.C i (U x) (x.map y))) :=
  Real.enorm_of_nonneg (arrayNorm_nonneg _)

theorem jetLength_regular (hU : ∀ x, SmoothArray x.I (U x)) (i : ℕ) : Regular (jetLength i U) :=
  length_regular fun x => (hU x).jet i

theorem size_jetLength (p : ℝ≥0∞) (i : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ) :
    size (fun x : SpatialLeaf Λ m => x.measure) p (jetLength i U) = fun x => x.jets p i (U x) :=
  funext fun x => size_length p (fun x => jet x.C i (U x)) x

theorem jetLength_row {i k : ℕ} (c : ℝ) (h : ∀ (x : SpatialLeaf Λ m) q,
    arrayNorm (jet x.C i (U x) q) ≤ c * arrayNorm (jet x.C k (V x) q)) :
    jetLength i U ≲ jetLength k V := .of_real (max c 0) fun z => by
  obtain ⟨x,y⟩ := z
  rw [jetLength_eq,jetLength_eq,← ENNReal.ofReal_mul (le_max_right _ _)]
  exact ENNReal.ofReal_le_ofReal ((h x _).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (arrayNorm_nonneg _)))

/-- `∑ |d^rU| |d^sV|` over `r+s = j` -/
def quadratic (j : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf Λ m, x.M → κ' → ℝ) (z : Σ x : SpatialLeaf Λ m, x.leaf) : ℝ≥0∞ :=
  ∑ e ∈ Finset.antidiagonal j, jetLength e.1 U z * jetLength e.2 V z

/-- `∑ |d^rU| |d^sV| |d^tW|` over `r+s+t = j` -/
def cubicSum (j : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf Λ m, x.M → κ' → ℝ) (W : ∀ x : SpatialLeaf Λ m, x.M → κ'' → ℝ)
    (z : Σ x : SpatialLeaf Λ m, x.leaf) : ℝ≥0∞ :=
  ∑ e ∈ Finset.antidiagonal j, ∑ e' ∈ Finset.antidiagonal e.2,
    jetLength e.1 U z * jetLength e'.1 V z * jetLength e'.2 W z

theorem quadratic_eq (j : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf Λ m, x.M → κ' → ℝ) (x : SpatialLeaf Λ m) (y : x.leaf) :
    quadratic j U V ⟨x,y⟩ = ENNReal.ofReal (leibniz x.C j (U x) (V x) (x.map y)) := by
  rw [leibniz,ENNReal.ofReal_sum_of_nonneg fun e _ => jetPair_nonneg x.C (U x) (V x) _ e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [jetLength_eq,jetLength_eq,jetPair,ENNReal.ofReal_mul (arrayNorm_nonneg _)]

theorem cubicSum_eq (j : ℕ) (U : ∀ x : SpatialLeaf Λ m, x.M → κ → ℝ)
    (V : ∀ x : SpatialLeaf Λ m, x.M → κ' → ℝ) (W : ∀ x : SpatialLeaf Λ m, x.M → κ'' → ℝ)
    (x : SpatialLeaf Λ m) (y : x.leaf) : cubicSum j U V W ⟨x,y⟩ =
      ENNReal.ofReal (cubic x.C j (U x) (V x) (W x) (x.map y)) := by
  have hn (e e' : ℕ × ℕ) : 0 ≤ arrayNorm (jet x.C e.1 (U x) (x.map y)) *
      arrayNorm (jet x.C e'.1 (V x) (x.map y)) :=
    mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)
  rw [cubic,ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
    mul_nonneg (hn e e') (arrayNorm_nonneg _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun e' _ => mul_nonneg (hn e e') (arrayNorm_nonneg _)]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [jetLength_eq,jetLength_eq,jetLength_eq,ENNReal.ofReal_mul (hn e e'),
    ENNReal.ofReal_mul (arrayNorm_nonneg _)]

section Sizes

variable (hU : ∀ x, SmoothArray x.I (U x)) (hV : ∀ x, SmoothArray x.I (V x))
  (hW : ∀ x, SmoothArray x.I (W x)) {p : ℝ≥0∞} {j : ℕ}
  {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}

include hU hV in
theorem quadratic_regular : Regular (quadratic j U V) :=
  .sum _ fun e _ => (jetLength_regular hU e.1).mul (jetLength_regular hV e.2)

include hU hV hW in
theorem cubicSum_regular : Regular (cubicSum j U V W) := .sum _ fun e _ => .sum _ fun e' _ =>
  ((jetLength_regular hU e.1).mul (jetLength_regular hV e'.1)).mul (jetLength_regular hW e'.2)

include hU hV in
/-- A common bound of the products with two factors. -/
theorem quadratic_size (hp : 1 ≤ p) (h : ∀ e ∈ Finset.antidiagonal j,
    size (fun x : SpatialLeaf Λ m => x.measure) p
      (fun z => jetLength e.1 U z * jetLength e.2 V z) ≲ G) :
    size (fun x : SpatialLeaf Λ m => x.measure) p (quadratic j U V) ≲ G :=
  Leafwise.size_sum hp _
    (fun e _ => (jetLength_regular hU e.1).mul (jetLength_regular hV e.2)) h

include hU hV hW in
/-- A common bound of the products with three factors. -/
theorem cubicSum_size (hp : 1 ≤ p)
    (h : ∀ e ∈ Finset.antidiagonal j, ∀ e' ∈ Finset.antidiagonal e.2,
      size (fun x : SpatialLeaf Λ m => x.measure) p
        (fun z => jetLength e.1 U z * jetLength e'.1 V z * jetLength e'.2 W z) ≲ G) :
    size (fun x : SpatialLeaf Λ m => x.measure) p (cubicSum j U V W) ≲ G := by
  have hr (e e' : ℕ × ℕ) :=
    ((jetLength_regular hU e.1).mul (jetLength_regular hV e'.1)).mul (jetLength_regular hW e'.2)
  exact Leafwise.size_sum hp _ (fun e _ => .sum _ fun e' _ => hr e e')
    fun e he => Leafwise.size_sum hp _ (fun e' _ => hr e e') (h e he)

end Sizes

theorem quadratic_mono {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {j : ℕ}
    {U' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₁ → ℝ}
    {V' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₂ → ℝ}
    (hU : ∀ i, jetLength i U ≲ jetLength i U') (hV : ∀ i, jetLength i V ≲ jetLength i V') :
    quadratic j U V ≲ quadratic j U' V' := .sum _ fun e he => ((hU e.1).mul (hV e.2)).trans
  (.of_le fun z => Finset.single_le_sum
    (f := fun e : ℕ × ℕ => jetLength e.1 U' z * jetLength e.2 V' z) (fun _ _ => zero_le) he)

theorem cubicSum_mono {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] {j : ℕ}
    {U' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₁ → ℝ}
    {V' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₂ → ℝ}
    {W' : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → κ₃ → ℝ}
    (hU : ∀ i, jetLength i U ≲ jetLength i U') (hV : ∀ i, jetLength i V ≲ jetLength i V')
    (hW : ∀ i, jetLength i W ≲ jetLength i W') : cubicSum j U V W ≲ cubicSum j U' V' W' :=
  .sum _ fun e he => .sum _ fun e' he' =>
    (((hU e.1).mul (hV e'.1)).mul (hW e'.2)).trans (.of_le fun z =>
      (Finset.single_le_sum (f := fun e' : ℕ × ℕ => jetLength e.1 U' z * jetLength e'.1 V' z *
        jetLength e'.2 W' z) (fun _ _ => zero_le) he').trans
      (Finset.single_le_sum (f := fun e : ℕ × ℕ => ∑ e' ∈ Finset.antidiagonal e.2,
        jetLength e.1 U' z * jetLength e'.1 V' z * jetLength e'.2 W' z) (fun _ _ => zero_le) he))

end Jets

/-! ### The lists of the elliptic step -/

section Lists

variable (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m)

/-- `P = (E₀,A₀)` -/
abbrev pair := Elliptic.unknown x.C x.B.B
/-- `L = (A,dB,a)` -/
abbrev lowers := Elliptic.lowerList x.C x.B.B
/-- `H = (A,dB,A₀)` -/
abbrev fields := Elliptic.fieldList x.C x.B.B
/-- `Z = (𝐑,dA,d²B,dA₀)` -/
abbrev uppers := Elliptic.upperList x.C x.B.B

theorem smooth_pair : SmoothArray x.I x.pair := x.smooth_E₀.joined x.smooth_A₀
theorem smooth_lowers : SmoothArray x.I x.lowers :=
  x.smooth_A.joined (x.smooth_B'.grad.joined x.smooth_a)
theorem smooth_fields : SmoothArray x.I x.fields :=
  x.smooth_A.joined (x.smooth_B'.grad.joined x.smooth_A₀)
theorem smooth_uppers : SmoothArray x.I x.uppers :=
  x.smooth_R.joined (x.smooth_A.grad.joined ((x.smooth_B'.jet 2).joined x.smooth_A₀.grad))

omit [Fintype κ''] in
theorem jet_joined (U : x.M → κ → ℝ) (V : x.M → κ' → ℝ) (i : ℕ) (q : x.M) :
    arrayNorm (jet x.C i (joined U V) q) ≤
      arrayNorm (jet x.C i U q) + arrayNorm (jet x.C i V q) ∧
    arrayNorm (jet x.C i U q) ≤ arrayNorm (jet x.C i (joined U V) q) ∧
    arrayNorm (jet x.C i V q) ≤ arrayNorm (jet x.C i (joined U V) q) :=
  words_joined x.C _ U V q

/-- The bound of the remainder and `A₀` by jets of `A`, `dB` and `A₀`. -/
theorem pair_le (i : ℕ) (q : x.M) : arrayNorm (jet x.C i x.pair q) ≤ linearBound errorMap *
    (arrayNorm (jet x.C i x.A q) + arrayNorm (jet x.C i (grad x.C x.B') q)) +
      arrayNorm (jet x.C i x.A₀ q) := by
  refine (x.jet_joined x.E₀ x.A₀ i q).1.trans (add_le_add ?_ le_rfl)
  have he : x.E₀ = fun p => errorMap (joined x.A (grad x.C x.B') p) := error_projection x.C x.B.B
  refine (congrArg (fun U => arrayNorm (jet x.C i U q)) he).trans_le ?_
  exact (words_linear_le x.C _ errorMap (x.smooth_A.joined x.smooth_B'.grad) q).trans
    (mul_le_mul_of_nonneg_left (x.jet_joined x.A (grad x.C x.B') i q).1
      (linearBound_nonneg errorMap))

/-- The jets of the unknowns in terms of `H` and `Z`. -/
theorem pair_jet (i : ℕ) (q : x.M) :
    arrayNorm (jet x.C i x.pair q) ≤
      (2 * linearBound errorMap + 1) * arrayNorm (jet x.C i x.fields q) ∧
    arrayNorm (jet x.C i (grad x.C x.pair) q) ≤
      (2 * linearBound errorMap + 1) * arrayNorm (jet x.C i x.uppers q) := by
  have hl := linearBound_nonneg errorMap
  have hs {a b c d : ℝ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
      linearBound errorMap * (a + b) + c ≤ (2 * linearBound errorMap + 1) * d := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add ha hb) hl]
  constructor
  · obtain ⟨-,h₁,h₂⟩ := x.jet_joined x.A (joined (grad x.C x.B') x.A₀) i q
    obtain ⟨-,h₃,h₄⟩ := x.jet_joined (grad x.C x.B') x.A₀ i q
    exact (x.pair_le i q).trans (hs h₁ (h₃.trans h₂) (h₄.trans h₂))
  · obtain ⟨-,-,h₁⟩ := x.jet_joined x.R
      (joined (grad x.C x.A) (joined (jet x.C 2 x.B') (grad x.C x.A₀))) i q
    obtain ⟨-,h₂,h₃⟩ := x.jet_joined (grad x.C x.A) (joined (jet x.C 2 x.B') (grad x.C x.A₀)) i q
    obtain ⟨-,h₄,h₅⟩ := x.jet_joined (jet x.C 2 x.B') (grad x.C x.A₀) i q
    refine (jet_gradient x.C x.pair i q).trans_le ((x.pair_le (i + 1) q).trans (hs ?_ ?_ ?_))
    · exact (jet_gradient x.C x.A i q).symm.trans_le (h₂.trans h₁)
    · exact ((jet_gradient x.C x.B' (i + 1) q).trans (jet_add x.C i 2 q)).trans_le
        (h₄.trans (h₃.trans h₁))
    · exact (jet_gradient x.C x.A₀ i q).symm.trans_le (h₅.trans (h₃.trans h₁))

theorem connection_jet (i : ℕ) (q : x.M) :
    arrayNorm (jet x.C i x.A q) ≤ 1 * arrayNorm (jet x.C i x.lowers q) ∧
    arrayNorm (jet x.C i x.A q) ≤ 1 * arrayNorm (jet x.C i x.fields q) := by
  rw [one_mul,one_mul]
  exact ⟨(x.jet_joined x.A _ i q).2.1,(x.jet_joined x.A _ i q).2.1⟩

/-- The equation of the potential on the leaf. -/
theorem lap_potential (l : Fin 3) (u v : Fin 4) (y : x.leaf) :
    x.C.lap (fun p => x.B.B l p u v) (x.map y) = -curlA x.C l (x.map y) u v :=
  x.datum.lap_potential l u v (by
    have h : x.t (x.map y) = x.time.val := x.level.full.subset (mem_range_self y)
    rw [h]
    exact x.time.2)

end Lists

/-- **The pointwise bound of `Δd^jP`.** -/
theorem lap_row (j : ℕ) :
    length (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => lapField x.C (jet x.C j x.pair)) ≲ fun z =>
      quadratic j lowers uppers z + cubicSum j lowers fields fields z := by
  obtain ⟨c,hc,h⟩ := laplacian_jet.{u₁,u₂,u₃,0,u₄}
    ((Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4)) j
  obtain ⟨Ψ,hΨ⟩ := Elliptic.source_class.{u₁,u₂,u₃,0,u₄}
  have hA : ∀ i, jetLength i (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.A) ≲
      jetLength i lowers := fun i => jetLength_row 1 fun x q => (x.connection_jet i q).1
  have hA' : ∀ i, jetLength i (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.A) ≲
      jetLength i fields := fun i => jetLength_row 1 fun x q => (x.connection_jet i q).2
  have hP : ∀ i, jetLength i (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.pair) ≲
      jetLength i fields := fun i => jetLength_row _ fun x q => (x.pair_jet i q).1
  have hP' : ∀ i, jetLength i (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => grad x.C x.pair) ≲
      jetLength i uppers := fun i => jetLength_row _ fun x q => (x.pair_jet i q).2
  have h₁ : length (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => lapField x.C (jet x.C j x.pair)) ≲
      fun z => jetLength j (fun x => lapField x.C x.pair) z +
        (quadratic j (fun x => x.A) (fun x => grad x.C x.pair) z +
          cubicSum j (fun x => x.A) (fun x => x.A) pair z) := .of_real c fun z => by
    obtain ⟨x,y⟩ := z
    rw [jetLength_eq,quadratic_eq,cubicSum_eq,← ENNReal.ofReal_add (leibniz_nonneg _ _ _ _ _)
      (cubic_nonneg _ _ _ _ _ _),← ENNReal.ofReal_add (arrayNorm_nonneg _)
        (add_nonneg (leibniz_nonneg _ _ _ _ _) (cubic_nonneg _ _ _ _ _ _)),← ENNReal.ofReal_mul hc]
    exact (Real.enorm_of_nonneg (arrayNorm_nonneg _)).trans_le
      (ENNReal.ofReal_le_ofReal (h x.C x.level x.smooth_pair y))
  have h₂ : jetLength j (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => lapField x.C x.pair) ≲
      fun z => quadratic j lowers uppers z + cubicSum j lowers fields fields z := by
    obtain ⟨a,ha,h₃⟩ : ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) q,
        arrayNorm (jet x.C j (tensorField x.lowers x.uppers) q) ≤
          a * leibniz x.C j x.lowers x.uppers q :=
      ⟨_,Nat.cast_nonneg _,fun x q => jet_tensor x.C x.smooth_lowers x.smooth_uppers j q⟩
    obtain ⟨b,hb,h₄⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) q,
        arrayNorm (jet x.C j (tensorField x.lowers (tensorField x.fields x.fields)) q) ≤
          b * cubic x.C j x.lowers x.fields x.fields q :=
      ⟨_,Nat.cast_nonneg _,fun x q =>
        jet_cubic x.C x.smooth_lowers x.smooth_fields x.smooth_fields j q⟩
    have hl := linearBound_nonneg Ψ
    refine .of_real (linearBound Ψ * (a + b)) fun z => ?_
    obtain ⟨x,y⟩ := z
    have hs : SmoothArray x.I (Elliptic.productList x.C x.B.B) :=
      (x.smooth_lowers.tensor x.smooth_uppers).joined
        (x.smooth_lowers.tensor (x.smooth_fields.tensor x.smooth_fields))
    have he := jet_restrict x.C x.level (SmoothArray.lapField x.smooth_pair)
      (linear_smooth Ψ hs) (hΨ x.C x.level x.h.vacuum x.h.coulomb x.B.smooth x.lap_potential) j y
    have h₅ := leibniz_nonneg x.C j x.lowers x.uppers (x.map y)
    have h₆ := cubic_nonneg x.C j x.lowers x.fields x.fields (x.map y)
    rw [jetLength_eq,quadratic_eq,cubicSum_eq,← ENNReal.ofReal_add h₅ h₆,
      ← ENNReal.ofReal_mul (mul_nonneg hl (add_nonneg ha hb)),he]
    refine ENNReal.ofReal_le_ofReal ((words_linear_le x.C _ Ψ hs (x.map y)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl
    refine (x.jet_joined _ _ j (x.map y)).1.trans ((add_le_add (h₃ x _) (h₄ x _)).trans ?_)
    nlinarith [mul_nonneg ha h₆,mul_nonneg hb h₅]
  exact h₁.trans (h₂.add (((quadratic_mono hA hP').trans (.of_le fun z => le_self_add)).add
    ((cubicSum_mono hA hA' hP).trans (.of_le fun z => le_add_self))))

end Curvature.Recovery.SpatialLeaf
