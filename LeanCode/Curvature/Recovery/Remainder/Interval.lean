import Curvature.LowReference.LowEstimates
import Curvature.Recovery.Datum.Facts

/-!
# Data and estimates on a recovery interval

Definition `st:fd179-1:interval`. The low estimates, the cap data, the normalized potential and two
phases with the comparison number 2 live on one product `[0,S] × ℝ³`. Every cut of positive length
has its own signed data for the entries of `d^j B`. The wave estimates bound the sizes of an order
`j ≥ 1` on a cut by `D_j` at its left end and by an additive function `𝓛_j` of the cut, which is at
most `√(2(b-a)) J_j`. The number `J_j` itself may be infinite. The arrays have the first matrix
index raised. Signed data for the lowered entries differ by row signs and have the same budgets.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Atoms.Radial (transform)
open Connection (Mat Setting lower sign)
open DivCurl (arrayNorm)
open Harmonic (X)
open LapseWords (dW)
open LowReference (LowEstimates whole)

/-! ### Signs -/

section Signs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {g : BilinearField I M} {t : M → ℝ} [MeasurableSpace M] {Φ : SignedPhases I g t} {μ : Measure M}
  {e : Fin 3 → ∀ p : M, TangentSpace I p} {J K : Set ℝ} {U : M → ℝ}

/-- Signed data for a multiple of a function, with the same labels, signs and births. The profiles
and their representatives are multiplied by the same number. -/
def SignedData.scale (D : SignedData Φ μ e J K U) (s : ℝ) :
    SignedData Φ μ e J K fun p => s * U p :=
  { D with
    smooth := (SmoothScalar.constant s).mul D.smooth
    f := fun γ => (s : ℂ) • D.f γ
    strong := D.strong.const_smul (s : ℂ)
    finite := by
      simp only [enorm_smul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact ENNReal.mul_lt_top enorm_lt_top D.finite
    G := fun z => (s : ℂ) * D.G z
    measurable_G := D.measurable_G.const_mul _
    represents := by
      filter_upwards [D.represents] with γ hγ
      rw [map_smul]
      filter_upwards [hγ,Lp.coeFn_smul (s : ℂ) (transform (D.f γ))] with z h₁ h₂
      rw [h₂,Pi.smul_apply,← h₁,smul_eq_mul]
    identity := by
      filter_upwards [D.identity] with p hp a
      have h : Φ.integrand D.sign D.birth (fun z => (s : ℂ) * D.G z) p (e a p) =
          fun z => (s : ℂ) * Φ.integrand D.sign D.birth D.G p (e a p) z := by
        funext z
        simp only [SignedPhases.integrand,mul_ite,mul_zero]
        exact if_congr Iff.rfl (by ring) rfl
      rw [h]
      refine ⟨(hp a).1.const_mul _,?_⟩
      rw [integral_const_mul,← (hp a).2,← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (DFunLike.congr_fun
        (Coarea.mvfderiv_scale s (D.smooth.mdifferentiable p)) (e a p)) }

theorem SignedData.scale_budget (D : SignedData Φ μ e J K U) (s : ℝ) :
    (D.scale s).budget = |s| * D.budget := by
  refine Eq.trans (integral_congr_ae (.of_forall fun γ => ?_)) (integral_const_mul |s| _)
  exact (norm_smul (s : ℂ) (D.f γ)).trans (congrArg (· * _) (Complex.norm_real s))

end Signs

/-- The lowered entries and the entries with the first index raised differ by the constant row
signs. By `Witnesses.scale` signed data for one of the two arrays give data for the other. -/
theorem lowered_entries {M ι : Type*} (U : ι → M → Mat) (p : M) (b : ι × Fin 4 × Fin 4) :
    matrices (fun i p => lower (U i p)) p b = sign b.2.1 * matrices U p b ∧
      matrices U p b = sign b.2.1 * matrices (fun i p => lower (U i p)) p b ∧
        |sign b.2.1| = 1 := by
  refine ⟨rfl,?_,?_⟩
  · change _ = sign b.2.1 * (sign b.2.1 * matrices U p b)
    rw [← mul_assoc,Connection.sign_mul,one_mul]
  · unfold sign
    split_ifs <;> simp

section Multiples

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} [MeasurableSpace M] {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  {h : FramedSlab C J P j} {hJ : Long J} {K : ClosedCut J} {Φ : SignedPhases I g t}
  {κ : Type*} [Fintype κ] {U V : M → κ → ℝ} {s : κ → ℝ} {r : ℕ}

/-- Signed data for the entries of `d^r U` give signed data for the entries of `d^r V` if `V`
arises from `U` by multiplication of every entry with a constant. -/
def FramedSlab.Witnesses.scale (D : h.Witnesses hJ K Φ (jet C r U)) (hU : SmoothArray I U)
    (hV : ∀ p b, V p b = s b * U p b) : h.Witnesses hJ K Φ (jet C r V) :=
  fun b => ((D b).scale (s b.2)).congr (funext fun p => by
    rw [show b = (b.1,b.2) from rfl,jet_apply,jet_apply,funext fun q => hV q b.2]
    exact (dW_const_mul C _ _ (hU b.2) p).symm)

/-- For the constants `±1` the labels, signs, births and budgets do not change. -/
theorem FramedSlab.Witnesses.scale_spec (D : h.Witnesses hJ K Φ (jet C r U))
    (hU : SmoothArray I U) (hV : ∀ p b, V p b = s b * U p b) (hs : ∀ b, |s b| = 1) :
    (∀ b, (D.scale hU hV b).labels = (D b).labels ∧ HEq (D.scale hU hV b).birth (D b).birth ∧
      HEq (D.scale hU hV b).sign (D b).sign ∧ (D.scale hU hV b).budget = (D b).budget) ∧
    sizeP (some (D.scale hU hV)) = sizeP (some D) := by
  have h₁ (b) : (D.scale hU hV b).budget = (D b).budget := by
    refine ((D b).scale_budget _).trans ?_
    rw [hs,one_mul]
  exact ⟨fun b => ⟨rfl,HEq.rfl,HEq.rfl,h₁ b⟩,
    Finset.sum_congr rfl fun b _ => congrArg ENNReal.ofReal (h₁ b)⟩

end Multiples

/-! ### The numerical bounds -/

/-- The numerical bounds of a recovery interval. The metric comparison and the comparison number of
the phases are 2. -/
structure IntervalConstants where
  /-- `C_l` -/
  low : ℝ
  /-- the constant `L` of the cap data -/
  cap : ℝ
  /-- the constant `C_S` of the cap data -/
  embedding : ℝ
  /-- the constant `C_H` of the cap data -/
  hessian : ℝ
  /-- `C_at` -/
  base : ℝ
  /-- `C_{at,j}` for `j ≥ 1` -/
  wave : ℕ → ℝ
  one_le_low : 1 ≤ low
  one_le_cap : 1 ≤ cap
  one_le_embedding : 1 ≤ embedding
  one_le_hessian : 1 ≤ hessian
  one_le_base : 1 ≤ base
  one_le_wave : ∀ j, 1 ≤ j → 1 ≤ wave j

/-- The numerical bounds of the order `m`. They include `C_{at,j}` only for `j ≤ m`. -/
def IntervalConstants.through (κ : IntervalConstants) (m : ℕ) : IntervalConstants :=
  { κ with
    wave := fun j => if j ≤ m then κ.wave j else 1
    one_le_wave := fun j hj => by
      split_ifs
      · exact κ.one_le_wave j hj
      · exact le_rfl }

theorem IntervalConstants.through_wave (κ : IntervalConstants) {j m : ℕ} (hj : j ≤ m) :
    (κ.through m).wave j = κ.wave j := if_pos hj

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-! ### Additive functions of cuts -/

section Additive

variable {J : Time.Interval}

/-- A finite nonnegative function of closed cuts which is additive on adjacent cuts and vanishes on
single times. -/
structure CutAdditive (A : ClosedCut J → ℝ) : Prop where
  nonneg : ∀ K, 0 ≤ A K
  point : ∀ s, A (.point s) = 0
  add : ∀ K₁ K₂ K : ClosedCut J, K₁.right = K₂.left → K.left = K₁.left → K.right = K₂.right →
    A K = A K₁ + A K₂

end Additive

/-! ### The data and the estimates -/

variable [MeasurableSpace M] {S : ℝ} (P : FramedProduct C 0 S 2) (B : Cartan.Potential I M)
  (Φ : FaceFamily I g t)

/-- Signed data on every cut of positive length, for all the entries of `d^j B` and all orders. The
families of different cuts are not related. -/
abbrev CutData : Type _ := ∀ K : ClosedCut P.J, K.left < K.right → ∀ j : ℕ,
  P.slab.Witnesses P.long K Φ.toSignedPhases (jet C j (matrices B.B))

variable {B Φ} (W : CutData P B Φ) (η : ℝ)

/-- The two estimates of the order `j` on a cut with the number `c`. -/
structure OrderEstimates (c : ℝ) (j : ℕ) (K : ClosedCut P.J) (hK : K.left < K.right) : Prop where
  fields : P.slab.sizeN K B j + P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j +
      FramedSlab.sizeP (some (W K hK j)) +
      ⨆ s : K.interval, P.slab.geometricSize η j (K.interval.inclusion K.subset s) ≤
    ENNReal.ofReal c * P.slab.sizeD K η j
  forcing : P.slab.sizeJ K B j + P.slab.sizeG K B j + P.slab.sizeV₀ K j + P.slab.sizeV₁ K j +
      P.slab.sizeX K B j + P.slab.sizeY K B j ≤ ENNReal.ofReal (c * η) * P.slab.sizeD K η j

/-- A lower-order bound at the order `m` with the numbers `c j`, `1 ≤ j < m`. -/
def LowerBound (m : ℕ) (c : ℕ → ℝ) : Prop := ∀ j, 1 ≤ j → j < m →
  ∀ (K : ClosedCut P.J) (hK : K.left < K.right), OrderEstimates P W η (c j) j K hK

/-- **Definition** `st:fd179-1:interval`. The size is `η` and `A j` is the function `𝓛_j`. The
conditions on `v = (d(Tn),Tq)` are those of `L⁶(dx)` and `L²(dx)` for the labels `x`. Finiteness
of the positive order quantities (LB4) is not assumed. -/
structure RecoveryInterval (A : ℕ → ClosedCut P.J → ℝ) (κ : IntervalConstants) : Prop where
  low : LowEstimates P B Φ κ.low η
  cap : CapSetting P B η κ.cap κ.embedding κ.hessian
  /-- the two phases of `st:fm145-1:fixed-phase` with `K_ph = 2` -/
  phases : P.FixedPhases Φ.u 2
  /-- `N_j < ∞` on `[0,S]` -/
  fields : ∀ j, 1 ≤ j → P.slab.sizeN (whole P) B j < ⊤
  /-- `D_j(s) < ∞` on every leaf -/
  sizes : ∀ j, 1 ≤ j → ∀ s, P.slab.geometricSize η j s < ⊤
  vector_six : ∀ s, MemLp (fun x => arrayNorm (temporalVector C (P.leaf s x))) 6 volume
  vector_two : ∀ s, MemLp (fun x => arrayNorm (grad C (temporalVector C) (P.leaf s x))) 2 volume
  /-- the wave estimate of order zero -/
  base : ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
    P.slab.sizeE P.long Φ K B 0 + FramedSlab.sizeP (some (W K hK 0)) ≤ ENNReal.ofReal (κ.base * η)
  /-- the wave estimates of positive order -/
  wave : ∀ j, 1 ≤ j → ∀ (K : ClosedCut P.J) (hK : K.left < K.right),
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + FramedSlab.sizeP (some (W K hK j)) ≤
      ENNReal.ofReal (κ.wave j) * (P.slab.sizeD K η j + ENNReal.ofReal (A j K))
  additive : ∀ j, 1 ≤ j → CutAdditive (A j)
  /-- `𝓛_j(I) ≤ √(2(b-a)) J_j(I)` -/
  majorant : ∀ j, 1 ≤ j → ∀ K : ClosedCut P.J, K.left < K.right →
    ENNReal.ofReal (A j K) ≤ ENNReal.ofReal √(2 * (K.right - K.left)) * P.slab.sizeJ K B j

namespace RecoveryInterval

variable {P W η} {A : ℕ → ClosedCut P.J → ℝ} {κ : IntervalConstants}
  (h : RecoveryInterval P W η A κ)
include h

/-- The sizes `N_j` and `D_j(s)` are finite on every cut and at every order. -/
theorem finite_fields (K : ClosedCut P.J) (j : ℕ) :
    P.slab.sizeN K B j < ⊤ ∧ ∀ s, P.slab.geometricSize η j s < ⊤ := by
  have hj : j ≤ max 1 j := le_max_right _ _
  have h₁ : 1 ≤ max 1 j := le_max_left _ _
  refine ⟨((P.slab.sizeN_mono hj).trans ?_).trans_lt (h.fields _ h₁),fun s =>
    (add_le_add_right (IsRiemannian.intrinsicSize_mono _ _ hj) _).trans_lt (h.sizes _ h₁ s)⟩
  exact Finset.sum_le_sum fun i _ => iSup_le fun s =>
    le_iSup_of_le (⟨s.val,K.subset s.property⟩ : (whole P).interval) le_rfl

/-- The energies, the endpoint norms and the budgets of positive order are finite on every cut of
positive length, before any finiteness of `J_j`. -/
theorem finite_wave {j : ℕ} (hj : 1 ≤ j) {K : ClosedCut P.J} (hK : K.left < K.right) :
    P.slab.sizeE P.long Φ K B j + P.slab.sizeS K B j + FramedSlab.sizeP (some (W K hK j)) < ⊤ :=
  (h.wave j hj K hK).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨(h.finite_fields K j).2 K.start,ENNReal.ofReal_lt_top⟩))

end RecoveryInterval

/-! ### All data with fixed bounds -/

set_option linter.checkUnivs false in
/-- A datum of `st:fd179-1:interval` with the numerical bounds `κ`, together with its spaces and all
its fields. -/
structure IntervalModel (κ : IntervalConstants) where
  {E : Type u₁}
  {H : Type u₂}
  {M : Type u₃}
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [topH : TopologicalSpace H]
  [topM : TopologicalSpace M]
  [charted : ChartedSpace H M]
  [measurable : MeasurableSpace M]
  [borel : BorelSpace M]
  {I : ModelWithCorners ℝ E H}
  [manifold : IsManifold I ∞ M]
  {g : BilinearField I M}
  {t : M → ℝ}
  C : Setting I g t
  S : ℝ
  P : FramedProduct C 0 S 2
  B : Cartan.Potential I M
  Φ : FaceFamily I g t
  W : CutData P B Φ
  η : ℝ
  A : ℕ → ClosedCut P.J → ℝ
  datum : RecoveryInterval P W η A κ

attribute [instance] IntervalModel.normed IntervalModel.inner IntervalModel.finite
  IntervalModel.topH IntervalModel.topM IntervalModel.charted IntervalModel.measurable
  IntervalModel.borel IntervalModel.manifold

namespace IntervalModel

variable {κ : IntervalConstants} (x : IntervalModel.{u₁,u₂,u₃} κ)

instance : SecondCountableTopology x.M := x.P.secondCountable

instance : T2Space x.M := x.P.hausdorff

/-- The lower-order bound at the order `m` with the numbers `c j`, `1 ≤ j < m`. -/
abbrev LowerBound (m : ℕ) (c : ℕ → ℝ) : Prop := Recovery.LowerBound x.P x.W x.η m c

end IntervalModel

end Curvature.Recovery
