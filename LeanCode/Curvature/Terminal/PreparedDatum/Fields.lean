import Curvature.Einstein.EuclideanNorms
import Curvature.Strategy.NormalGraph.PrefixData
import Curvature.Terminal.Budget
import Curvature.Terminal.InitialEnd
import Curvature.Terminal.PreparedInput

/-!
# The coordinate datum of a prepared input

Lemma 131.21, `st:fd198-2:datum`, the coordinate part. The physical pair of a prepared input is
complete maximal vacuum data on `ℝ³` with `e/2 ≤ g₀ ≤ 2e`. The weights of the sizes `M_{j,b}` are at
least one on `D_xg₀` and `k₀`, so both arrays lie in every `H^q(dx)`. The full weighted square sums
are at most `√2 M_{j,b}`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Coulomb (Mat₃)
open Extension.Classical (matrixField Final.metricField eSym)
open Extension.DatumNorms (bufferSize extensionSize referenceSize datumSize)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Atoms.NormalizedWeights (scaleH scaleK)
open Sobolev (axis classicalGradient directional coordinateDirections)
open Strategy.NormalGraph (SpaceData)
open Weighted (MemSobolev MemWeighted unweightedNorm weightedNorm)

/-! ### Membership of arrays -/

section Arrays

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : ℕ}

theorem memSobolev_zero : MemSobolev ⊤ q fun _ : X => (0:E) := by
  refine Einstein.memSobolev_of_jets contDiffOn_const fun α => ?_
  have h (l : List X) : directional l (fun _ : X => (0:E)) = fun _ => 0 := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      funext x
      change fderiv ℝ (directional l fun _ : X => (0:E)) x v = 0
      rw [ih,fderiv_const_apply]
      rfl
  rw [h]
  exact MemLp.zero

theorem memSobolev_sum {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (h : ∀ i ∈ s, MemSobolev ⊤ q (f i)) : MemSobolev ⊤ q fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memSobolev_zero
  | insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self i s)
    have h₂ := (ih fun j hj => h j (Finset.mem_insert_of_mem hj)).linear
      (-ContinuousLinearMap.id ℝ E)
    refine (h₁.sub h₂).congr (.of_forall fun x => ?_)
    change f i x - -(∑ j ∈ s, f j x) = ∑ j ∈ insert i s, f j x
    rw [sub_neg_eq_add,Finset.sum_insert hi]

end Arrays

/-- A matrix field with entries in `H^q(dx)` lies in `H^q(dx)`. -/
theorem memSobolev_entries {F : X → Mat₃} {q : ℕ} (h : ∀ a b, MemSobolev ⊤ q fun x => F x a b) :
    MemSobolev ⊤ q F := by
  have hs := memSobolev_sum (Finset.univ : Finset (Fin 3 × Fin 3)) (q := q)
    (f := fun ab x => F x ab.1 ab.2 • (Matrix.single ab.1 ab.2 (1:ℝ) : Mat₃)) fun ab _ =>
      (h ab.1 ab.2).linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single ab.1 ab.2 1))
  refine hs.congr (.of_forall fun x => ?_)
  change ∑ ab : Fin 3 × Fin 3, F x ab.1 ab.2 • (Matrix.single ab.1 ab.2 (1:ℝ) : Mat₃) = F x
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single (F x)).symm

/-- A gradient with components in `H^q(dx)` lies in `H^q(dx)`. -/
theorem memSobolev_gradient {F : X → Mat₃} {q : ℕ}
    (h : ∀ i, MemSobolev ⊤ q fun x => fderiv ℝ F x (axis i)) :
    MemSobolev ⊤ q (classicalGradient F) := by
  have hs := memSobolev_sum (Finset.univ : Finset (Fin 3)) (q := q)
    (f := fun i x => PiLp.single 2 i (fderiv ℝ F x (axis i))) fun i _ =>
      (h i).linear (LinearMap.toContinuousLinearMap
        (LinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → Mat₃)).symm.toLinearMap
          (LinearMap.single ℝ (fun _ : Fin 3 => Mat₃) i)))
  refine hs.congr (.of_forall fun x => ?_)
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp [classicalGradient]
  rfl

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P)

/-- The physical metric as a field of forms on `ℝ³`. -/
def metric : BilinearField 𝓘(ℝ,X) X := Final.metricField (scaleH D.input.w.g)

/-- The physical second form as a field of forms on `ℝ³`. -/
def second : BilinearField 𝓘(ℝ,X) X := Final.metricField (scaleK 1 D.input.w.k)

theorem components_metricField (G : X → Extension.Classical.Sym) :
    components (Final.metricField G) = matrixField G := by
  funext x
  ext i j
  refine (Extension.Classical.Final.metricField_apply G x (axis i) (axis j)).trans ?_
  simp [axis,matrixField]

/-- The Cartesian components are the arrays `g₀` and `k₀`. -/
theorem components_eq : components D.metric = D.g₀ ∧ components D.second = D.k₀ :=
  ⟨(components_metricField _).trans D.input.h_eq.symm,
    (components_metricField _).trans D.input.l_eq.symm⟩

/-- The physical pair is complete maximal vacuum initial data on `ℝ³`. -/
theorem space : SpaceData D.metric D.second := by
  have h := D.input.physical
  exact (Strategy.NormalGraph.spaceData_iff h.smooth.1 h.smooth.2 h.elliptic).mpr h.constrained

theorem comparable : MetricWeights.Comparable D.metric 2 := fun x v => by
  have h := D.input.physical.elliptic x v
  rw [metric,Extension.Classical.Final.metricField_apply]
  exact ⟨(by norm_num : (2:ℝ)⁻¹ = 1/2) ▸ h.1,h.2.trans (by nlinarith [sq_nonneg ‖v‖])⟩

/-- The full weighted square sums are at most `√2 M_{j,b}`, hence finite. -/
theorem coordinateSize_le (j : ℕ) :
    Budget.coordinateSize D.metric D.second j ≤ ENNReal.ofReal √2 * D.weightedSize j ∧
      Budget.coordinateSize D.metric D.second j < ⊤ := by
  obtain ⟨hg,hk,-⟩ := D.fields.1
  have he : Budget.coordinateSize D.metric D.second j = datumSize referenceSize D.g₀ D.k₀ j := by
    rw [Budget.coordinateSize,D.components_eq.1,D.components_eq.2]
    exact (congrArg₂ (· + ·) (Extension.DatumNorms.sizes_eq (hg.sub contDiff_const) _ _).2.2
      (Extension.DatumNorms.sizes_eq hk _ _).2.2).symm
  obtain ⟨h₁,h₂,-⟩ := Extension.DatumNorms.datum_norms hg hk j
  have h : Budget.coordinateSize D.metric D.second j ≤
      ENNReal.ofReal √2 * D.weightedSize j := by
    rw [he,D.weightedSize_eq]
    exact h₁.trans (mul_le_mul_right h₂ _)
  exact ⟨h,h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.weightedSize_finite j))⟩

/-- The weighted memberships of both arrays at every order. -/
theorem weighted_mem (j : ℕ) : MemWeighted ⊤ j (-1/2) (fun x => D.g₀ x - 1) ∧
    MemWeighted ⊤ j (-3/2) D.k₀ := by
  obtain ⟨hg,hk,-⟩ := D.fields.1
  have h := (D.coordinateSize_le j).2
  rw [Budget.coordinateSize,D.components_eq.1,D.components_eq.2] at h
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.mp h
  exact ⟨⟨(Extension.DatumNorms.smooth_local (hg.sub contDiff_const) j).1,
      (Budget.weightedNorm_mono ⊤ (Nat.le_add_right j 2) _ _).trans_lt h₁⟩,
    ⟨(Extension.DatumNorms.smooth_local hk j).1,
      (Budget.weightedNorm_mono ⊤ (Nat.le_add_right j 1) _ _).trans_lt h₂⟩⟩

/-- The arrays `D_xg₀` and `k₀` lie in `H^q(dx)` for every q. -/
theorem unweighted_mem (q : ℕ) :
    MemSobolev ⊤ q (classicalGradient D.g₀) ∧ MemSobolev ⊤ q D.k₀ := by
  obtain ⟨hg,hk,-⟩ := D.fields.1
  have hg' : ContDiff ℝ ∞ fun x => D.g₀ x - 1 := hg.sub contDiff_const
  constructor
  · refine memSobolev_gradient fun i => memSobolev_entries fun a b => ?_
    have hL : [axis i].Perm (coordinateDirections (Mixed.unitIndex i)) := by
      rw [Weighted.coordinateDirections_unit]
    have hd : Weighted.degree (Mixed.unitIndex i) = 1 := Weighted.degree_unit i
    have h := Budget.entry_norm hg' a b hL (δ := -1/2) (by rw [hd]; norm_num) q ⊤
    have he : directional [axis i] (fun x => (D.g₀ x - 1) a b) =
        fun x => fderiv ℝ D.g₀ x (axis i) a b := by
      rw [Budget.directional_entry hg']
      funext x
      have hf : fderiv ℝ (fun x => D.g₀ x - 1) x = fderiv ℝ D.g₀ x := fderiv_sub_const _
      exact congrArg (fun T : X →L[ℝ] Mat₃ => T (axis i) a b) hf
    rw [he] at h
    refine ⟨?_,h.trans_lt (D.weighted_mem _).1.2⟩
    have hs : ContDiff ℝ ∞ fun x => fderiv ℝ D.g₀ x (axis i) a b :=
      (RicciCoordinates.coord a b).contDiff.comp
        ((hg.fderiv_right (by simp)).clm_apply contDiff_const)
    exact Weighted.classical_localSobolev (hs.of_le (mod_cast le_top)).contDiffOn
  · refine memSobolev_entries fun a b => ?_
    have h := Budget.entry_norm hk a b (β := 0) (L := []) (by simp [coordinateDirections])
      (δ := -3/2) (by norm_num [Weighted.degree]) q ⊤
    refine ⟨?_,h.trans_lt (D.weighted_mem _).2.2⟩
    have hs : ContDiff ℝ ∞ fun x => D.k₀ x a b := (RicciCoordinates.coord a b).contDiff.comp hk
    exact Weighted.classical_localSobolev (hs.of_le (mod_cast le_top)).contDiffOn

/-- The bounds of `st:fm198-1:physical-data`(1) with `Λ₀ = 2`. -/
theorem cartesianBounds : CartesianBounds D.metric D.second 2 where
  one_le := one_le_two
  comparable := D.comparable
  metric_weighted := by rw [D.components_eq.1]; exact (D.weighted_mem 2).1
  second_weighted := by rw [D.components_eq.2]; exact (D.weighted_mem 1).2
  gradient q := by rw [D.components_eq.1]; exact (D.unweighted_mem q).1
  second q := by rw [D.components_eq.2]; exact (D.unweighted_mem q).2

/-- **The physical pair is initial coordinate data with `Λ₀ = 2`**, in the identity chart. -/
def coordinates : InitialCoordinates D.space.datum 2 := D.space.initialCoordinates D.cartesianBounds

/-- The first derivatives of the metric have length at most `d` in `L²(dx)`. -/
theorem gradient_le : eLpNorm (classicalGradient D.g₀) 2 volume ≤ ENNReal.ofReal D.d := by
  obtain ⟨hg,-⟩ := D.fields.1
  have h := Atoms.NormalizedWeights.gradient_bound hg (1 : Mat₃)
  rw [← NormalRecord.bufferSize_eq (hg.sub contDiff_const)] at h
  rw [D.ofReal_d,D.weightedSize_eq]
  exact h.trans le_self_add

end PreparedInput
end Curvature.Terminal
