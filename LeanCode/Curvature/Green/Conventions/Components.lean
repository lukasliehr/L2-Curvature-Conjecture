import Curvature.Green.Conventions.Frame

/-!
# Measurability characterized by local frame components

For `st:green:conventions` (1), the component functions are extended
by zero outside their frame domain. They characterize measurability
for every base σ-algebra containing the opens, in particular the
completion as well as the Borel σ-algebra.
-/

open Filter MeasureTheory Set Bundle FiberBundle Module TopologicalSpace
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace ENNReal
noncomputable section

namespace Curvature.Green

open Hilbert.Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {ι : Type*} {k : ℕ∞ω}
    {v : ι → ∀ x, V x} {O : Set M} {s : ∀ x, V x}

variable [SecondCountableTopology M] [ContMDiffVectorBundle ∞ F V I]

/-- Coefficients in all smooth frames of the given rank. -/
def MeasurableComponents (I : ModelWithCorners ℝ E H) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [MeasurableSpace M]
    (s : ∀ x, V x) : Prop :=
  ∀ O : Set M, IsOpen O → ∀ v : Fin (finrank ℝ F) → ∀ x, V x,
    ∀ h : IsLocalFrameOn I F ∞ v O, ∀ i, Measurable (fun x => h.coeff i x (s x))

theorem measurable_iff_components [MeasurableSpace M] [OpensMeasurableSpace M] :
    MeasurableSection F s ↔ MeasurableComponents I F s := by
  refine ⟨fun hs _ ho _ h i => frame_coeff_measurable h ho hs i,fun hs => ?_⟩
  apply (measurableSection_iff s).mpr
  intro e he
  letI : MeasurableSpace F := borel _
  letI : BorelSpace F := ⟨rfl⟩
  let b := finBasis ℝ F
  let h := e.isLocalFrameOn_localFrame_baseSet I ∞ b
  let c := fun i x => h.coeff i x (s x)
  have hc (i) : Measurable (c i) := hs _ e.open_baseSet _ h i
  have hm : Measurable (fun x : e.baseSet => ∑ i, c i x.val • b i) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((hc i).comp measurable_subtype_coe).smul measurable_const
  have heq : (fun x : e.baseSet => ∑ i, c i x.val • b i) =
      fun x : e.baseSet => (e (TotalSpace.mk' F x.val (s x.val))).2 := by
    funext x
    have hh := congrArg (e.continuousLinearMapAt ℝ x.val) (h.coeff_sum_eq s x.property)
    rw [e.continuousLinearMapAt_apply_of_mem ℝ x.property,map_sum] at hh
    apply Eq.trans _ hh.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,e.localFrame_apply_of_mem_baseSet b x.property,Trivialization.basisAt,
      Basis.map_apply,e.continuousLinearMapAt_apply_of_mem ℝ x.property]
    exact congrArg (c i x.val • ·) ((e.linearEquivAt ℝ x.val x.property).apply_symm_apply (b i)).symm
  rw [heq] at hm
  exact hm

end Curvature.Green
