import Curvature.Recovery.Datum.SourceNorms
import Curvature.Recovery.Order.Dominated
import Curvature.Recovery.Order.EllipticCommutator

/-!
# Recovery of the top derivative of the inverse source

Lemma `st:fd178-1:inverse`. For `u = d^(m-1) G` the generating identity
`ΔG = -□ curl A - [□,Δ]B` and the commutator of `Δ` with the words of length `m - 1` bound `Δu` in
`L²(dV)` by `C η Y_m`. Every commutator product has one or two factors `A` in `L^∞` and one factor
`G`, so the cap product estimate applies. The Hessian inequality on almost every leaf gives `d²u`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Pointwise Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.FixedFace (Dominated)
open TimeBound (finite_ae)

variable {κ : ForcingConstants} {m : ℕ}

/-! ### The equation on the leaves -/

section Single

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- `-ΔB = curl A` at every point of the slab -/
theorem leaf_equation (p : x.M) (a : Fin 3 × Fin 4 × Fin 4) :
    -lapField x.C x.B' p a = curl x.C x.A p a := by
  obtain ⟨s,y,rfl⟩ := x.exists_leaf p
  exact ((FramedSlab.normalized_iff.mp x.datum.potential a.1 a.2.1 a.2.2 s).2.2 y).trans
    (congrFun (congrFun (matrices_curlA x.C) _) a)

/-- `ΔG = -□ curl A - [□,Δ]B` at every point of the slab -/
theorem wave_equation : lapField x.C x.G = fun p a => -x.curlWave p a - x.leafWave p a :=
  funext fun p => funext fun a => Generating.laplacian_wave x.C x.leaf_equation p a

theorem smooth_curlWave : SmoothArray x.I x.curlWave := fun a =>
  box_smooth x.C (x.smooth_A.curl a)

theorem smooth_leafWave : SmoothArray x.I x.leafWave := fun a =>
  (box_smooth x.C (lap_smooth x.C (x.smooth_B' a))).sub
    (lap_smooth x.C (box_smooth x.C (x.smooth_B' a)))

theorem wave_jet (r : ℕ) (p : x.M) : arrayNorm (jet x.C r (lapField x.C x.G) p) ≤
    arrayNorm (jet x.C r x.curlWave p) + arrayNorm (jet x.C r x.leafWave p) := by
  refine le_trans (le_of_eq ?_) (DivCurl.arrayNorm_add _ _)
  rw [x.wave_equation]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun ⟨w,a⟩ _ => ?_)
  rw [jet_apply,dW_sub x.C _ (x.smooth_curlWave a).neg (x.smooth_leafWave a),
    dW_neg x.C _ (x.smooth_curlWave a),Pi.add_apply,jet_apply,jet_apply]
  ring

/-- The norm in `L²(dV)` is monotone in the length. -/
theorem bulk_mono {ι ι' : Type*} [Fintype ι] [Fintype ι'] {U : x.M → ι → ℝ} {V : x.M → ι' → ℝ}
    (h : ∀ p, arrayNorm (U p) ≤ arrayNorm (V p)) : x.leaves.bulk U ≤ x.leaves.bulk V := by
  refine ENNReal.rpow_le_rpow (lintegral_mono fun s => lintegral_mono fun y =>
    mul_le_mul_left (ENNReal.rpow_le_rpow ?_ two_pos.le) _) (by norm_num)
  rw [Real.enorm_of_nonneg (arrayNorm_nonneg _),Real.enorm_of_nonneg (arrayNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h _)

theorem bulk_add {f h : x.M → ℝ} (hf : Measurable f) (hh : Measurable h) :
    x.leaves.bulk (single fun p => f p + h p) ≤
      x.leaves.bulk (single f) + x.leaves.bulk (single h) := by
  have h₁ := x.bulk_finset Finset.univ (F := ![f,h]) (Fin.forall_fin_two.mpr ⟨hf,hh⟩)
  rw [Fin.sum_univ_two] at h₁
  refine le_trans (le_of_eq ?_) h₁
  exact congrArg (fun F => x.leaves.bulk (single F))
    (funext fun p => (Fin.sum_univ_two fun i => ![f,h] i p).symm)

/-- A bound of the length of an array by a multiple of a measurable function -/
theorem bulk_majorant {ι : Type*} [Fintype ι] {U : x.M → ι → ℝ} {f : x.M → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ p, arrayNorm (U p) ≤ c * f p) :
    x.leaves.bulk U ≤ ENNReal.ofReal c * x.leaves.bulk (single f) := by
  refine (x.bulk_mono (V := single fun p => c * f p) fun p =>
    (h p).trans ((le_abs_self _).trans_eq (single_length (fun p => c * f p) p).symm)).trans ?_
  rw [x.bulk_scalar (hf.const_mul c),x.bulk_scalar hf]
  refine (eLpNorm_const_smul_le (c := c) (f := f)).trans_eq ?_
  rw [Real.enorm_of_nonneg hc]

end Single

/-! ### The commutator products -/

namespace ProductBound

variable {L₁ L₂ L₃ : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ} {p₁ p₂ p₃ : ℝ≥0∞} {i₁ i₂ i₃ : ℕ}

/-- Two lengths, the second one in `L²` in time -/
theorem two (hp : p₁⁻¹ + p₂⁻¹ = 2⁻¹) (hi : i₁ + i₂ ≤ m) (h₁ : LengthBound ⊤ p₁ L₁ fun x => x.X' i₁)
    (h₂ : LengthBound 2 p₂ L₂ fun x => x.X' i₂) :
    ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m => {fun y => L₁ x y * L₂ x y} := by
  refine .of_lengths (b := 2) le_rfl (P := ![p₁,p₂]) (Q := ![⊤,2]) (i := ![i₁,i₂])
    (L := ![L₁,L₂]) (by simpa [Fin.sum_univ_two] using hp) (Fin.forall_fin_two.mpr
      ⟨.inr rfl,.inl rfl⟩) ?_ (by simpa [Fin.sum_univ_two] using hi)
        (Fin.forall_fin_two.mpr ⟨h₁,h₂⟩) ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp
  · rintro x _ rfl y
    rw [Fin.prod_univ_two]
    exact (abs_of_nonneg (mul_nonneg (h₁.nonneg x y) (h₂.nonneg x y))).le

/-- Three lengths, the last one in `L²` in time -/
theorem three (hp : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 2⁻¹) (hi : i₁ + i₂ + i₃ ≤ m)
    (h₁ : LengthBound ⊤ p₁ L₁ fun x => x.X' i₁) (h₂ : LengthBound ⊤ p₂ L₂ fun x => x.X' i₂)
    (h₃ : LengthBound 2 p₃ L₃ fun x => x.X' i₃) :
    ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m => {fun y => L₁ x y * L₂ x y * L₃ x y} := by
  refine .of_lengths (b := 3) (by norm_num) (P := ![p₁,p₂,p₃]) (Q := ![⊤,⊤,2])
    (i := ![i₁,i₂,i₃]) (L := ![L₁,L₂,L₃]) (by simpa [Fin.sum_univ_three] using hp)
    (Fin.forall_fin_succ.mpr ⟨.inr rfl,Fin.forall_fin_two.mpr ⟨.inr rfl,.inl rfl⟩⟩) ?_
    (by simpa [Fin.sum_univ_three] using hi)
    (Fin.forall_fin_succ.mpr ⟨h₁,Fin.forall_fin_two.mpr ⟨h₂,h₃⟩⟩) ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp
  · rintro x _ rfl y
    rw [Fin.prod_univ_three]
    exact (abs_of_nonneg (mul_nonneg (mul_nonneg (h₁.nonneg x y) (h₂.nonneg x y))
      (h₃.nonneg x y))).le

end ProductBound

theorem A_length_top {i : ℕ} (h : i + 1 ≤ m) : LengthBound ⊤ ⊤
    (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) i) fun x => x.X' (i + 1) :=
  (A_top h).length (fun x => x.smooth_A) fun _ => le_rfl

theorem G_length {l : ℕ} (h : l + 1 ≤ m) : LengthBound 2 2
    (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.G) (l + 1)) fun x => x.X' l :=
  ((G_row (Nat.succ_pos l) h).weaken fun x => (mul_le_of_le_one_left' x.eta_le_one).trans
    ((x.D_le_H l).trans (x.H_le_X l))).length fun x => x.smooth_G

/-- `d^i A d^(l+1) G` with `i + l + 1 = m` -/
theorem bracket_product {i l : ℕ} (h : i + l + 1 = m) :
    ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
      {fun y => entryLength (fun x => x.A) i x y * entryLength (fun x => x.G) (l + 1) x y} :=
  .two (by simp) (by omega) (A_length_top (by omega)) (G_length (by omega))

/-- `d^i A d^k A d^l G` with `i + k + l + 1 = m`. For `l = 0` all factors are in `L⁶`. -/
theorem square_product {i k l : ℕ} (h : i + k + l + 1 = m) :
    ProductBound fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
      {fun y => entryLength (fun x => x.A) i x y * entryLength (fun x => x.A) k x y *
        entryLength (fun x => x.G) l x y} := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have h₆ {i : ℕ} (hi : i ≤ m) : LengthBound ⊤ 6
        (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) i) fun x => x.X' i :=
      (A_six hi).length (fun x => x.smooth_A) fun _ => le_rfl
    have hG : LengthBound 2 6 (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.G) 0)
        fun x => x.X' 0 :=
      (G_six.weaken fun x => (mul_le_of_le_one_left' x.eta_le_one).trans
        ((x.eta_le_H 0).trans (x.H_le_X 0))).length fun x => x.smooth_G
    exact .three (Leafwise.exponent_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) (by omega) (h₆ (by omega)) (h₆ (by omega)) hG
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hl
    exact .three (by simp) (by omega) (A_length_top (by omega)) (A_length_top (by omega))
      (G_length (by omega))

/-! ### The Laplacian of `d^(m-1) G` -/

theorem X_le_Y (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.X' m ≤ x.Y := le_self_add.trans le_self_add

theorem Y_lt_top (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.Y < ⊤ :=
  (x.datum.budget_lt_top le_rfl).2.2.2

/-- A product bound for single functions on each slab -/
theorem ProductBound.dominated {F : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ℝ}
    (h : ProductBound fun x => {F x}) :
    (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.leaves.bulk (single (F x))) ≲
      fun x => x.eta * x.Y := by
  obtain ⟨c,-,hc⟩ := h
  exact .of_real c fun x => (hc x _ rfl).trans
    (mul_le_mul_right (mul_le_mul_right x.X_le_Y _) _)

section Sums

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

theorem A_measurable (i : ℕ) :
    Measurable (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.A) i x) :=
  measurable_length (x.smooth_A.jet i).measurable

theorem G_measurable (i : ℕ) :
    Measurable (entryLength (fun x : ForcingModel.{u₁,u₂,u₃} κ m => x.G) i x) :=
  measurable_length (x.smooth_G.jet i).measurable

/-- The products `d^i A d^(l+1) G` with `i + l = r` -/
def bracketSums (r : ℕ) (y : x.M) : ℝ := ∑ e ∈ Finset.antidiagonal r,
  entryLength (fun x => x.A) e.1 x y * entryLength (fun x => x.G) (e.2 + 1) x y

/-- The products `d^i A d^k A d^l G` with `i + k + l = r` -/
def squareSums (r : ℕ) (y : x.M) : ℝ := ∑ e ∈ Finset.antidiagonal r,
  ∑ e' ∈ Finset.antidiagonal e.2, entryLength (fun x => x.A) e.1 x y *
    entryLength (fun x => x.A) e'.1 x y * entryLength (fun x => x.G) e'.2 x y

theorem bracketSums_measurable (r : ℕ) : Measurable (x.bracketSums r) :=
  Finset.measurable_sum _ fun _ _ => (x.A_measurable _).mul (x.G_measurable _)

theorem square_measurable (e e' : ℕ × ℕ) : Measurable fun y => entryLength (fun x => x.A) e.1 x y *
    entryLength (fun x => x.A) e'.1 x y * entryLength (fun x => x.G) e'.2 x y :=
  ((x.A_measurable _).mul (x.A_measurable _)).mul (x.G_measurable _)

theorem squareSums_measurable (r : ℕ) : Measurable (x.squareSums r) :=
  Finset.measurable_sum _ fun e _ => Finset.measurable_sum _ fun e' _ => x.square_measurable e e'

end Sums

theorem bracketSums_norm {r : ℕ} (hr : r + 1 = m) : (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    x.leaves.bulk (single (x.bracketSums r))) ≲ fun x => x.eta * x.Y := by
  refine .le_of (fun x => x.bulk_finset _ fun e => (x.A_measurable e.1).mul (x.G_measurable _))
    (.sum _ fun e he => ?_)
  have := Finset.mem_antidiagonal.mp he
  exact (bracket_product (by omega)).dominated

theorem squareSums_norm {r : ℕ} (hr : r + 1 = m) : (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    x.leaves.bulk (single (x.squareSums r))) ≲ fun x => x.eta * x.Y := by
  refine .le_of (fun x => x.bulk_finset _ fun e =>
    Finset.measurable_sum _ fun e' _ => x.square_measurable e e') (.sum _ fun e he => ?_)
  refine .le_of (fun x => x.bulk_finset _ (x.square_measurable e)) (.sum _ fun e' he' => ?_)
  have := Finset.mem_antidiagonal.mp he
  have := Finset.mem_antidiagonal.mp he'
  exact (square_product (by omega)).dominated

/-- The two sources, from `st:fd178-1:sources` -/
theorem sources_norm {r : ℕ} (hr : r + 1 = m) : (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    x.leaves.bulk (jet x.C r x.curlWave) + x.leaves.bulk (jet x.C r x.leafWave)) ≲
      fun x => x.eta * x.Y := by
  obtain ⟨c,-,hs⟩ := differentiated_sources.{u₁,u₂,u₃} κ m
  obtain rfl : r = m - 1 := by omega
  exact .of_real c fun x => le_self_add.trans (hs x)

/-- `‖Δ d^(m-1) G‖ ≲ η Y_m` in `L²(dV)` -/
theorem inverse_laplacian {r : ℕ} (hr : r + 1 = m) : (fun x : ForcingModel.{u₁,u₂,u₃} κ m =>
    x.leaves.bulk (lapField x.C (jet x.C r x.G))) ≲ fun x => x.eta * x.Y := by
  obtain ⟨c,hc,hl⟩ := laplacian_jet.{u₁,u₂,u₃,0,0} (Fin 3 × Fin 4 × Fin 4) r
  refine .le_of (fun x => ?_)
    (((sources_norm hr).add ((bracketSums_norm hr).add (squareSums_norm hr))).scale c)
  have hJ : Measurable fun y => arrayNorm (jet x.C r x.curlWave y) :=
    measurable_length (x.smooth_curlWave.jet r).measurable
  have hK : Measurable fun y => arrayNorm (jet x.C r x.leafWave y) :=
    measurable_length (x.smooth_leafWave.jet r).measurable
  have hB := x.bracketSums_measurable r
  have hS := x.squareSums_measurable r
  have h₀ {ι : Type} [Fintype ι] (U : x.M → ι → ℝ) :
      x.leaves.bulk (single fun y => arrayNorm (U y)) ≤ x.leaves.bulk U := x.bulk_mono fun y =>
    (single_length _ y).trans_le (abs_of_nonneg (arrayNorm_nonneg _)).le
  refine (x.bulk_majorant ((hJ.add hK).add (hB.add hS)) hc fun y => ?_).trans (mul_le_mul_right
    ((x.bulk_add (hJ.add hK) (hB.add hS)).trans (add_le_add ((x.bulk_add hJ hK).trans
      (add_le_add (h₀ _) (h₀ _))) (x.bulk_add hB hS))) _)
  obtain ⟨s,z,rfl⟩ := x.exists_leaf y
  refine (hl x.C (x.P.slab.level s) x.smooth_G z).trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine add_le_add (x.wave_jet r _) (add_le_add (le_of_eq ?_) le_rfl)
  exact Finset.sum_congr rfl fun e _ => congrArg _ (jet_gradient x.C x.G e.2 _)

/-! ### The Hessian inequality on almost every leaf -/

/-- The third inequality of (i) on the set of times with finite norms, squared and integrated -/
theorem hessian_row {ι : Type*} [Fintype ι] {r : ℕ}
    {U : ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.M → ι → ℝ} (hU : ∀ x, SmoothArray x.I (U x))
    {f f₀ f₁ : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞} (h₀ : TimeBound 2 6 r U f₀)
    (hf₀ : ∀ x, f₀ x < ⊤) (h₁ : TimeBound 2 2 (r + 1) U f₁) (hf₁ : ∀ x, f₁ x < ⊤)
    (h₂ : (fun x => x.leaves.mixed 2 2 (lapField x.C (jet x.C r (U x)))) ≲ f)
    (hf : ∀ x, f x < ⊤) : TimeBound 2 2 (2 + r) U f := by
  refine Dominated.trans ?_ h₂
  refine .of_real (Fintype.card ((Fin r → Fin 3) × ι) * κ.low) fun x => ?_
  have hm (i : ℕ) (p : ℝ≥0∞) : Measurable (x.jets p i (U x)) :=
    x.P.slab.measurable_over x.K ((hU x).jet (C := x.C) i) p
  have hm₂ : Measurable (x.leaves.slice 2 (lapField x.C (jet x.C r (U x)))) :=
    x.P.slab.measurable_over x.K (((hU x).jet (C := x.C) r).lapField (C := x.C)) 2
  have ht {g F : ForcingModel.{u₁,u₂,u₃} κ m → ℝ≥0∞} (h : F ≲ g) (hg : g x < ⊤) : F x < ⊤ := by
    obtain ⟨c,-,hc⟩ := h.bound
    exact (hc x).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)
  have a₀ := finite_ae (hm r 6).aemeasurable (ht h₀ (hf₀ x))
  have a₁ := finite_ae (hm (r + 1) 2).aemeasurable (ht h₁ (hf₁ x))
  have a₂ := finite_ae hm₂.aemeasurable (ht h₂ (hf x))
  refine (eLpNorm_mono_enorm_ae (g := fun s => ENNReal.ofReal (Fintype.card ((Fin r → Fin 3) × ι) *
    κ.low) * x.leaves.slice 2 (lapField x.C (jet x.C r (U x))) s) ?_).trans_eq
      (extended_norm_scale hm₂.aemeasurable _ 2)
  filter_upwards [a₀,a₁,a₂] with s h₀ h₁ h₂
  have h₃ : x.leaves.slice 2 (grad x.C (jet x.C r (U x))) s < ⊤ :=
    (x.grad_jets 2 r (U x) s).trans_lt h₁
  rw [enorm_eq_self,enorm_eq_self]
  exact (x.jets_jet 2 r (U x) s 2).symm.trans_le
    ((x.datum.inputs s).array_second ((hU x).jet r) h₀ h₃ h₂)

/-- **Lemma** `st:fd178-1:inverse`, `‖d^(m+1) G‖ ≤ C η Y_m` in `L²(dV)`. One constant serves all
data with the fixed parameters. -/
theorem inverse_source_norm (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m,
      x.P.slab.sizeG x.K x.B m ≤ ENNReal.ofReal c * (ENNReal.ofReal x.η * x.Y) := by
  cases m with
  | zero => exact ⟨1,le_rfl,fun x => absurd x.datum.order (by norm_num)⟩
  | succ r =>
    have hD (x : ForcingModel.{u₁,u₂,u₃} κ (r + 1)) {j : ℕ} (hj : j ≤ r + 1) :
        x.eta * x.D j < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((x.D_le_H j).trans_lt (x.datum.budget_lt_top hj).1)
    have hY (x : ForcingModel.{u₁,u₂,u₃} κ (r + 1)) : x.eta * x.Y < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.Y_lt_top
    have h₁ : TimeBound 2 2 (r + 1) (fun x : ForcingModel.{u₁,u₂,u₃} κ (r + 1) => x.G)
        fun x => x.eta * x.D r := G_row (Nat.succ_pos r) le_rfl
    have h₂ : (fun x : ForcingModel.{u₁,u₂,u₃} κ (r + 1) =>
        x.leaves.mixed 2 2 (lapField x.C (jet x.C r x.G))) ≲ fun x => x.eta * x.Y :=
      .le_of (fun x => x.mixed_le_bulk _) ((inverse_laplacian rfl).scale √2)
    have key : TimeBound 2 2 (2 + r) (fun x : ForcingModel.{u₁,u₂,u₃} κ (r + 1) => x.G)
        fun x => x.eta * x.Y := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact hessian_row (fun x => x.smooth_G) G_six (fun x =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) h₁
            (fun x => hD x (Nat.zero_le _)) h₂ hY
      · have h₀ := TimeBound.six (fun x : ForcingModel.{u₁,u₂,u₃} κ (r + 1) => x.smooth_G)
          (G_row hr (Nat.le_succ r)) (fun x => hD x (by omega)) h₁
        exact hessian_row (fun x => x.smooth_G) h₀ (fun x => hD x (Nat.le_succ r)) h₁
          (fun x => hD x (Nat.le_succ r)) h₂ hY
    obtain ⟨c,hc₁,hc⟩ := key.bound
    refine ⟨c,hc₁,fun x => le_trans ?_ (hc x)⟩
    have h := (x.leaves.bulk_bounds (fun s y => x.P.lapse_range _) (jet x.C (2 + r) x.G)).2
    rw [Real.sqrt_one,ENNReal.ofReal_one,one_mul] at h
    rw [show 2 + r = r + 1 + 1 by omega] at h ⊢
    exact h

end Curvature.Recovery.ForcingModel
