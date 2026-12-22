import Curvature.Optical.AngularGeometry.Connection
import Curvature.Geometry.RicciFrames
import Curvature.Geometry.Bianchi

/-!
# Curvature in a chart, including its caps

The curvature of `st:geometry:curvature-def` computed with differentials within the
slab. It is the usual curvature of the metric in the interior. The curvature symmetries
and the vacuum equation hold at an included cap by continuity. The Ricci identity for
fields which depend on the angle is a direct coordinate computation.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.LocalMetric

open Chart (Form Lin composeGamma curvatureOp christoffel curvatureValue)

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (P : LocalMetric V Θ)
    {q : V × Θ} {Y Z : V × Θ → V}

/-- The curvature operator `R(X,Y)Z = [D_X,D_Y]Z - D_{[X,Y]}Z` in coordinates. -/
def Rop (z : V) : Lin V (Lin V (Lin V V)) :=
  (fderivWithin ℝ P.Γ P.S z + composeGamma (P.Γ z)) -
    (fderivWithin ℝ P.Γ P.S z + composeGamma (P.Γ z)).flip

theorem Rop_apply (z X Y Z : V) : P.Rop z X Y Z =
    fderivWithin ℝ P.Γ P.S z X Y Z + P.Γ z X (P.Γ z Y Z) -
      (fderivWithin ℝ P.Γ P.S z Y X Z + P.Γ z Y (P.Γ z X Z)) := rfl

/-- The covariant curvature `R(X,Y,Z,U) = g(R(X,Y)U,Z)`. -/
def four (z X Y Z U : V) : ℝ := P.g z (P.Rop z X Y U) Z

/-- The Ricci form `Ric(Y,Z) = tr (X ↦ R(X,Y)Z)`. -/
def ricci [FiniteDimensional ℝ V] (z Y Z : V) : ℝ :=
  LinearMap.trace ℝ V ((((P.Rop z).flip Y).flip Z).toLinearMap)

/-- The open part of the chart. -/
def interiorSet : Set V := interior P.S ∩ P.U

theorem interior_open : IsOpen P.interiorSet := isOpen_interior.inter P.openU
theorem interior_sub : P.interiorSet ⊆ P.toPatch.K := inter_subset_inter_left _ interior_subset

theorem interior_dense : P.toPatch.K ⊆ closure P.interiorSet := by
  intro z hz
  have h := mem_closure_iff_nhds.mp (P.dense hz.1)
  refine mem_closure_iff_nhds.mpr fun t ht => ?_
  obtain ⟨y,hy,hy'⟩ := h (t ∩ P.U) (inter_mem ht (P.openU.mem_nhds hz.2))
  exact ⟨y,hy.1,hy',hy.2⟩

theorem interior_metric : Chart.IsMetricOn P.g P.interiorSet where
  isOpen := P.interior_open
  smooth := P.smooth_g.mono P.interior_sub
  symm z hz := P.symm z (P.interior_sub hz)
  invertible z hz := P.invertible z (P.interior_sub hz)

variable {P}

theorem Γ_interior {z : V} (hz : z ∈ P.interiorSet) : P.Γ z = christoffel P.g z := by
  rw [Γ,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.1)]
  rfl

theorem Rop_interior {z : V} (hz : z ∈ P.interiorSet) :
    P.Rop z = curvatureOp (christoffel P.g) z := by
  have he : P.Γ =ᶠ[𝓝 z] christoffel P.g :=
    eventually_of_mem (P.interior_open.mem_nhds hz) fun w hw => Γ_interior hw
  rw [Rop,fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.1),he.fderiv_eq,
    Γ_interior hz]
  rfl

theorem four_interior {z : V} (hz : z ∈ P.interiorSet) (X Y Z U : V) :
    P.four z X Y Z U = curvatureValue P.g z X Y Z U := by rw [four,Rop_interior hz]; rfl

theorem four_sub (z X Y Z Z' U : V) :
    P.four z X Y (Z-Z') U = P.four z X Y Z U - P.four z X Y Z' U := map_sub _ _ _

theorem four_swap_first (z X Y Z U : V) : P.four z X Y Z U = -P.four z Y X Z U := by
  simp only [four,Rop_apply,map_sub,sub_apply,neg_sub]

theorem ricci_interior [FiniteDimensional ℝ V] {z : V} (hz : z ∈ P.interiorSet) (Y Z : V) :
    P.ricci z Y Z = Chart.ricci P.g z Y Z := by
  rw [ricci,Rop_interior hz]
  rfl

variable [CompleteSpace V]

variable (P) in
theorem smooth_Rop : ContDiffOn ℝ ∞ P.Rop P.toPatch.K := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ P.Γ P.S) P.toPatch.K := by
    refine (P.smooth_Γ.fderivWithin P.uniqueK (by simp)).congr fun z hz => ?_
    exact (fderivWithin_inter (P.openU.mem_nhds hz.2)).symm
  have hq : ContDiffOn ℝ ∞ (fun z => composeGamma (P.Γ z)) P.toPatch.K := by
    let L : Lin (Lin V (Lin V V)) (Lin (Lin V V) (Lin V (Lin V V))) :=
      (ContinuousLinearMap.compL ℝ V V V).precompR V |>.flip
    exact (L.contDiff.comp_contDiffOn P.smooth_Γ).clm_comp P.smooth_Γ
  exact (hd.add hq).sub ((Chart.flipOp (E := V) (F := Lin V V)).contDiff.comp_contDiffOn
    (hd.add hq))

variable (P) in
theorem continuous_four (X Y Z U : V) : ContinuousOn (fun z => P.four z X Y Z U) P.toPatch.K :=
  (P.smooth_g.continuousOn.clm_apply (((P.smooth_Rop.continuousOn.clm_apply
    continuousOn_const).clm_apply continuousOn_const).clm_apply continuousOn_const)).clm_apply
      continuousOn_const

omit [CompleteSpace V] in
/-- A continuous identity extends from the interior to the caps. -/
theorem extend {F : Type*} [TopologicalSpace F] [T2Space F] {φ ψ : V → F}
    (h : ∀ z ∈ P.interiorSet, φ z = ψ z) (hφ : ContinuousOn φ P.toPatch.K)
    (hψ : ContinuousOn ψ P.toPatch.K) {z : V} (hz : z ∈ P.toPatch.K) : φ z = ψ z :=
  Set.EqOn.of_subset_closure h hφ hψ P.interior_sub P.interior_dense hz

theorem four_swap_last {z : V} (hz : z ∈ P.toPatch.K) (X Y Z U : V) :
    P.four z X Y Z U = -P.four z X Y U Z :=
  extend (fun z hz => by
    change P.four z X Y Z U = -P.four z X Y U Z
    rw [four_interior hz,four_interior hz,P.interior_metric.curvatureValue_swap_last hz])
    (P.continuous_four X Y Z U) (P.continuous_four X Y U Z).neg hz

theorem four_pair {z : V} (hz : z ∈ P.toPatch.K) (X Y Z U : V) :
    P.four z X Y Z U = P.four z Z U X Y :=
  extend (fun z hz => by
    rw [four_interior hz,four_interior hz,P.interior_metric.pair_symmetry hz])
    (P.continuous_four X Y Z U) (P.continuous_four Z U X Y) hz

theorem four_cyclic {z : V} (hz : z ∈ P.toPatch.K) (X Y Z U : V) :
    P.four z X Y Z U + P.four z Y Z X U + P.four z Z X Y U = 0 :=
  extend (fun z hz => by
    change P.four z X Y Z U + P.four z Y Z X U + P.four z Z X Y U = 0
    rw [four_interior hz,four_interior hz,four_interior hz,P.interior_metric.cyclic hz])
    (((P.continuous_four X Y Z U).add (P.continuous_four Y Z X U)).add (P.continuous_four Z X Y U))
    continuousOn_const hz

/-- The vacuum equation extends to the caps. -/
theorem ricci_zero [FiniteDimensional ℝ V]
    (h : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) {z : V} (hz : z ∈ P.toPatch.K) (Y Z : V) :
    P.ricci z Y Z = 0 := by
  refine extend (φ := fun z => P.ricci z Y Z) (ψ := fun _ => 0) (fun z hz => ?_) ?_
    continuousOn_const hz
  · rw [ricci_interior hz,h z hz]
    rfl
  · have hc : ContinuousOn (fun z => ((P.Rop z).flip Y).flip Z) P.toPatch.K := by
      have h1 := (Chart.flipOp (E := V) (F := Lin V V)).continuous.comp_continuousOn
        P.smooth_Rop.continuousOn
      exact ((Chart.flipOp (E := V) (F := V)).continuous.comp_continuousOn
        (h1.clm_apply continuousOn_const)).clm_apply continuousOn_const
    exact (Chart.traceL (E := V)).continuous.comp_continuousOn hc

/-! ### The Ricci identity -/

theorem cov_field (hY : P.Smooth Y) (hZ : P.Smooth Z) (hq : q ∈ P.R) (X : V) :
    P.cov (fun q => P.cov Y q (Z q)) q X =
      P.cov (fun w => P.cov Y w (Z q)) q X - P.cov Y q (P.Γ q.1 X (Z q)) +
        P.cov Y q (P.cov Z q X) := by
  have h := P.smooth_cov hY
  rw [cov_apply (Y := fun q => P.cov Y q (Z q)),cov_apply (Y := fun w => P.cov Y w (Z q)),
    LocalMetric.D,LocalMetric.D,Patch.D_apply h hZ hq,Patch.D_at h hq,P.cov_apply Z,map_add]
  change _ + P.cov Y q (P.toPatch.D Z q X) + _ = _ + _ - _ + (P.cov Y q (P.toPatch.D Z q X) + _)
  abel

theorem second_symm (hY : P.Smooth Y) (hq : q ∈ P.R) (X Z : V) :
    (P.cov (fun w => P.cov Y w Z) q X - P.cov Y q (P.Γ q.1 X Z)) -
      (P.cov (fun w => P.cov Y w X) q Z - P.cov Y q (P.Γ q.1 Z X)) =
        P.Rop q.1 X Z (Y q) := by
  have hG : P.Smooth (fun q => P.Γ q.1) := .lift P.smooth_Γ
  have h (X Z : V) : P.cov (fun w => P.cov Y w Z) q X = P.D (P.D Y) q X Z +
      (fderivWithin ℝ P.Γ P.S q.1 X Z (Y q) + P.Γ q.1 Z (P.D Y q X)) +
        P.Γ q.1 X (P.D Y q Z + P.Γ q.1 Z (Y q)) := by
    rw [cov_apply]
    congr 1
    change P.toPatch.D (fun w => P.toPatch.D Y w Z + P.Γ w.1 Z (Y w)) q X = _
    rw [Patch.D_add (hY.D.at Z) ((hG.at Z).apply hY) hq,add_apply,Patch.D_at hY.D hq,
      Patch.D_apply (hG.at Z) hY hq,Patch.D_at hG hq]
    rfl
  rw [h,h,show P.D (P.D Y) q X Z = _ from hY.second_symm hq X Z,Γ_symm hq Z X,Rop_apply]
  simp only [map_add]
  abel

/-- The Ricci identity `R(X,Z)Y` for fields in all three slots, in coordinates. -/
theorem ricci_identity {X : V × Θ → V} (hY : P.Smooth Y) (hX : P.Smooth X) (hZ : P.Smooth Z)
    (hq : q ∈ P.R) :
    P.cov (fun q => P.cov Y q (Z q)) q (X q) - P.cov (fun q => P.cov Y q (X q)) q (Z q) -
      P.cov Y q (P.cov Z q (X q) - P.cov X q (Z q)) = P.Rop q.1 (X q) (Z q) (Y q) := by
  rw [cov_field hY hZ hq,cov_field hY hX hq,← second_symm hY hq,map_sub]
  abel

end Curvature.Optical.AngularGeometry.LocalMetric
