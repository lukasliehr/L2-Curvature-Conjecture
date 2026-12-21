import Curvature.Einstein.Filled.Low

/-!
# Canonical solution on the common half-width

Theorem 27.57. The reduced equation and the strict domain of
dependence are kept on the open slab. The estimates, including
the two one-sided continuity statements, hold on the closed slab
of half its width.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled

open EndWaves.Transfer (Window Bound stateRow metricRow)
open Iteration (Domain size pathSize Curve Uniform openSlab metricField timeJet)
open Weighted (weight)
open Sobolev (classicalGradient axis)
open Reduction (State E decode)
open CanonicalSlab (initial initialMetric initialVelocity strictRegion)

variable {T t Λ L M B : ℝ} {C : ℕ → ℕ → ℝ} {h k : ConstraintFields.Field}
    {G : Iteration.Field E} {U : Iteration.Field State}

structure Packet (hΛ : 1 ≤ Λ) (a D : ℝ) (highBound : ℕ → ℝ → ℝ)
    (h k : ConstraintFields.Field) (g : X → Sym 4) : Prop where
  solves : Solves (openSlab (2*a)) reducedSource g
  values : MapsTo g (openSlab (2*a)) (K Λ)
  reduced : ∀ x ∈ openSlab (2*a), reducedAt g x
  data : HasData (openSlab (2*a)) g (CanonicalData.g₀ h) (CanonicalData.g₁ h k)
  vacuum : ∀ O : Set Domain, IsOpen O → ConstraintFields.Vacuum O h k →
    ∀ x ∈ strictRegion (2*a) (cW hΛ) O, Chart.ricci (metric g) x = 0 ∧
      ∀ i, scalarWave g (coordinate i) x = 0
  table : Table a g D
  high : ∀ i : ℕ, 1 ≤ i → ∀ j : ℝ, ∀ hj : 0 ≤ j,
    Ordered.RealBound i j hj (Icc (-a) a) g (highBound i j)

namespace Half

variable (hT : 0 < T) (hu : Uniform Λ T L C (initialMetric h) (initialVelocity h k) G U)
local notation "I" => Icc (-(T/2)) (T/2)

theorem half (hT : 0 < T) : T/2 ∈ Ioo (0:ℝ) T := ⟨by linarith,by linarith⟩

theorem point_mem (hT : 0 < T) (s) (hs : s ∈ I) (x) : point s x ∈ openSlab T :=
  Iteration.point_mem_openSlab ⟨by linarith [hs.1],by linarith [hs.2]⟩ x

theorem metric_eq (G : Iteration.Field E) : metricRow (metricField G) = G := by
  funext s x
  change entryEquiv 4 (metricField G (point s x)) = _
  rw [Iteration.metricField_point]
  exact (entryEquiv 4).apply_symm_apply _

include hT hu

theorem state_eq (s) (hs : s ∈ I) (x) : StateEquation.state (metricField G) (point s x) = U s x := by
  apply Reduction.toJet.injective
  rw [StateEquation.state_jet,hu.state _ (point_mem hT s hs x),Iteration.inSpacetime_point]

theorem state_slice (ht : t ∈ I) : stateRow (metricField G) t = U t :=
  funext (state_eq hT hu _ ht)

theorem smooth : Curve I ⊤ (stateRow (metricField G)) :=
  (hu.smooth _ (half hT)).congr (fun _ hs x => (state_eq hT hu _ hs x).symm)

theorem initial_metric : G 0 = initialMetric h := by
  funext x
  have he := (hu.data x (Iteration.point_mem_openSlab ⟨neg_lt_zero.mpr hT,hT⟩ x)).1
  rw [Iteration.metricField_point,Function.comp_apply] at he
  exact decode.injective he

theorem initial_state : stateRow (metricField G) 0 = initial h k := by
  have h₀ : (0:ℝ) ∈ I := ⟨neg_nonpos.mpr (half hT).1.le,(half hT).1.le⟩
  rw [state_slice hT hu h₀]
  apply Iteration.initialState_iff.mpr
  constructor
  · intro x
    have hx := point_mem hT 0 h₀ x
    have he := (hu.data x hx).2
    rw [jetWithin_eq (mem_interior_iff_mem_nhds.mpr
      ((Iteration.isOpen_openSlab _).mem_nhds hx)),hu.state _ hx,Iteration.inSpacetime_point,
      Reduction.toJet_apply,Function.comp_apply] at he
    exact decode.injective he
  · intro x i
    have hx := point_mem hT 0 h₀ x
    have hd := (hu.solves.smooth.contDiffAt
      ((Iteration.isOpen_openSlab _).mem_nhds hx)).differentiableAt (by simp)
    let Z := entryEquiv 4 ∘ metricField G
    have hs := EndWaves.Transfer.slice_space
      (Z := Z) ((entryEquiv 4).differentiableAt.comp _ hd) i
    change fderiv ℝ Z (point 0 x) (axis i.succ) =
      fderiv ℝ (metricRow (metricField G) 0) x (axis i) at hs
    rw [metric_eq,initial_metric hT hu] at hs
    rw [← hs]
    have he := congrFun (hu.state _ hx) i.succ
    rw [Iteration.inSpacetime_point] at he
    unfold Z
    rw [((entryEquiv 4).hasFDerivAt.comp _ hd.hasFDerivAt).fderiv]
    apply decode.injective
    exact ((entryEquiv 4).symm_apply_apply _).trans he

def window (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hs : T ≤ 1) :
    Window Λ L (T/2) (metricField G) where
  elliptic := hΛ
  cap := hL
  time := (half hT).1
  short := by linarith
  Ω := openSlab T
  domain := Iteration.isOpen_openSlab _
  slab := point_mem hT
  smooth := hu.solves.smooth
  values := hu.values
  reduced := hu.reduced
  lift := (smooth hT hu).atOrder 2
  regular := ((smooth hT hu).regular 2).of_le (by simp)
  represents := fun _ ht => (smooth hT hu).represents 2 ht
  bound := fun t ht => by
    rw [state_slice hT hu ht]
    exact ((hu.smooth _ (half hT)).size_le_pathSize isCompact_Icc 2 ht).trans (hu.low _ (half hT))

theorem base (hC : 0 ≤ C 0 2) (hm : InitialControl h k M) :
    Low.Base (T/2) ((1+C 0 2)*M) (metricField G) := by
  have hp := (Iteration.size_nonneg _ _).trans hm.state_bound
  have hi : M ≤ (1+C 0 2)*M := le_mul_of_one_le_left hp (le_add_of_nonneg_right hC)
  refine ⟨hp.trans hi,fun t ht => ?_,?_,?_⟩
  · have hb := hu.high _ (half hT) 0 2
    rw [show timeJet (T/2) 0 U = U by funext s x; simp [timeJet]] at hb
    rw [state_slice hT hu ht]
    refine ((hu.smooth _ (half hT)).size_le_pathSize isCompact_Icc 2 ht).trans (hb.trans ?_)
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hm.state_bound
      (Iteration.size_nonneg _ _) (by positivity)
  · rw [Low.difference,metric_eq,initial_metric hT hu]
    exact hm.base_bound.mono hi
  · rw [EndWaves.Transfer.gradient,initial_state hT hu]
    exact hm.gradient_bound.mono hi

theorem table (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hs : T ≤ 1)
    (hC : 0 ≤ C 0 2) (hm : InitialControl h k M) (he : Low.Energy Λ L B) (hb : 1 ≤ B) :
    Table (T/2) (metricField G) (Low.totalFactor Λ L B * ((1+C 0 2)*M)) := by
  refine Low.table (window hT hu hΛ hL hs) (base hT hu hC hm) he hb ?_ (smooth hT hu)
  have he' : Low.difference (metricField G) = fun t x => G t x - entryEquiv 4 eta := by
    funext t x
    rw [Low.difference,metric_eq]
    rfl
  rw [he']
  exact hu.intersection _ (half hT)

end Half
end Curvature.Einstein.Filled
