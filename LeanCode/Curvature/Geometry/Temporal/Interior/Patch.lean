import Curvature.Geometry.Temporal.Interior.Basis
import Curvature.Geometry.Temporal.Interior.Model
import Curvature.Geometry.Temporal.Regularity

/-!
# An open patch of a normal parametrization

For `st:fd010-1:normal-velocity`, pull an ambient metric germ back
to the parameter chart around an interior point. Within this patch
both components and velocities are computed in the fixed ambient
vector space.
-/

open Filter Set Manifold IsManifold
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Temporal.Interior

open Harmonic (X)
open Chart (Form IsMetricOn christoffel)
open NormalEvolution (time space)
open AlongMap (part)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

abbrev position (I : ModelWithCorners ℝ E H) (F : ℝ × N → M)
    (χ : OpenPartialHomeomorph N X) (a : M) : Model → E :=
  extChartAt I a ∘ inLabels F χ

variable [FiniteDimensional ℝ E]

/-- A fixed model metric representing the ambient metric at all points
of a neighbourhood in the open time interior. -/
structure Patch (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X)
    (a : M) (B : E → Form E) (O : Set Model) : Prop where
  atlas : χ ∈ maximalAtlas S ∞ N
  metric : IsMetricOn B univ
  isOpen : IsOpen O
  inside : O ⊆ interior J.carrier ×ˢ χ.target
  chart : O ⊆ region I J F χ a
  representative : ∀ z ∈ O, ∃ U, MetricRepresentative I g a (inLabels F χ z) B U

variable {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}
    {B : E → Form E} {U : Set E} {O : Set Model}

theorem patch (P : Parametrization I g J t F) (hχ : χ ∈ maximalAtlas S ∞ N)
    (hz : z ∈ interior J.carrier ×ˢ χ.target)
    (A : MetricRepresentative I g a (inLabels F χ z) B U) :
    ∃ (C : E → Form E) (O : Set Model), z ∈ O ∧ Patch P χ a C O ∧
      christoffel C (position I F χ a z) = christoffel B (position I F χ a z) := by
  obtain ⟨C,V,hC,hV,hv,hsub,he⟩ := extend A.metric A.mem
  let W := (interior J.carrier ×ˢ χ.target) ∩ inLabels F χ ⁻¹' (extChartAt I a).source
  let D := W ∩ position I F χ a ⁻¹' V
  have hw : IsOpen W := ((P.inLabels_continuous χ).mono
    (prod_mono interior_subset Subset.rfl)).isOpen_inter_preimage
      (isOpen_interior.prod χ.open_target) (isOpen_extChartAt_source _)
  have hw' : W ⊆ region I J F χ a :=
    fun _ hy => ⟨⟨interior_subset hy.1.1,hy.1.2⟩,hy.2⟩
  have hd : IsOpen D := ((P.chart_continuous χ a).mono hw').isOpen_inter_preimage hw hV
  refine ⟨C,D,⟨⟨hz,A.source⟩,hv⟩,⟨hχ,hC,hd,fun _ hy => hy.1.1,
    fun _ hy => hw' hy.1,?_⟩,hC.christoffel_eqOn A.metric hV.uniqueDiffOn
      (subset_univ V) hsub he hv⟩
  intro y hy
  exact ⟨V,hy.1.2,hy.2,hC.mono hV (subset_univ _),
    fun _ hr => (he hr.2).trans (A.agrees ⟨hr.1,hsub hr.2⟩)⟩

omit [FiniteDimensional ℝ E] in
private theorem joint {f : Model → E} (ho : IsOpen O) (hf : Parameter.OnBoxes O f) :
    ContDiffOn ℝ 1 f O := by
  apply ho.contDiffOn_iff.mpr
  intro y hy
  obtain ⟨K,V,hy',hk⟩ := NormalEvolution.box hf ho hy
  exact hk.joint.contDiffAt ((isOpen_interior.prod hk.openSpace).mem_nhds hy')

omit [FiniteDimensional ℝ E] in
theorem part_space {f : Model → E} (hd : DifferentiableAt ℝ f z) (i : Fin 3) :
    part (space i) f z = fderiv ℝ (fun y => f (z.1,y)) z.2 (Sobolev.axis i) :=
  (velocity_eq hd (space i)).symm.trans (tangent_eq hd i)

namespace Patch

variable {P : Parametrization I g J t F} (R : Patch P χ a B O)

include R

theorem position_regular : Parameter.OnBoxes O (position I F χ a) :=
  fun K V hK hn hv hs => P.regular χ R.atlas a K V hK hn hv (hs.trans R.chart)

theorem position_diff (hz : z ∈ O) : DifferentiableAt ℝ (position I F χ a) z :=
  ((joint R.isOpen R.position_regular).contDiffAt (R.isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem speed (hz : z ∈ O) :
    part (time 3) (position I F χ a) z = P.n χ z • P.T χ a z := by
  obtain ⟨s,x⟩ := z
  have hd := (P.velocity s (R.chart hz).1.1 (χ.symm x) a (R.chart hz).2).hasDerivAt
    (mem_interior_iff_mem_nhds.mp (R.inside hz).1)
  have he : HasDerivAt (fun r => position I F χ a (r,x))
      (P.n χ (s,x) • P.T χ a (s,x)) (s+0) := by
    rw [add_zero]
    rw [normalVelocity,map_smul] at hd
    exact hd
  apply HasLineDerivAt.lineDeriv
  simpa [HasLineDerivAt,time,Prod.mk_add_mk] using he.comp_const_add s 0

theorem part_e (hz : z ∈ O) (i : Fin 3) :
    part (space i) (position I F χ a) z = P.e χ a i z :=
  part_space (R.position_diff hz) i

theorem tangent (hz : z ∈ O) (i : Fin 3) :
    NormalEvolution.tangent E (position I F χ a) i z = P.e χ a i z :=
  tangent_eq (R.position_diff hz) i

variable [IsManifold I ∞ M] [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold S ∞ N]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] (h : Space I g J t)

include h

theorem normal_regular : Parameter.OnBoxes O (P.T χ a) :=
  fun K V hK hn hv hs => P.normal_regular h R.atlas a K V hK hn hv (hs.trans R.chart)

theorem normal_diff (hz : z ∈ O) : DifferentiableAt ℝ (P.T χ a) z :=
  ((joint R.isOpen (R.normal_regular h)).contDiffAt (R.isOpen.mem_nhds hz)).differentiableAt (by simp)

end Patch
end Curvature.Temporal.Interior
