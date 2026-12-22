import Curvature.Optical.CutTrace.Positive
import Curvature.Optical.CutTrace.Transport

/-!
# The five fields entering the trace proposition

All columns are those of the given parallel frame. The energy
comparison is applied with the same K and the same small parameter
for all tensor orders at once.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time)
open Sharp.Frame (basis SlabField Word Smooth)
open ClosedData

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s K η b : ℝ} (H : Hodge.Setting s E M) {z : Base}

local notation "W" => ClosedData.cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)

theorem kappa_smooth : Smooth s H.kappa := by
  intro i j z hz
  have hx := mem_chart_source E (H.x z)
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (H.x z)
  exact (H.one_ext hξ hz hx (H.d.kappaIn_ext hξ (H.mem hz) hx)
    (fun _ hw hw' => H.kappa_chart hξ hw hw') i j).regular hz

theorem kP_chart {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas S ∞ M)
    (hz : z ∈ W) (hx : H.x z ∈ χ.source) (u v : X) :
    bilinear (H.kP z) u v = H.d.kPIn χ (H.P.ΦIn χ z) (H.P.ZIn χ z u) (H.P.ZIn χ z v) := by
  rw [Hodge.Geometry.kP,bilinear_ofBilinear,H.d.kPIn_apply,H.proj_Z hχ hz hx,H.proj_Z hχ hz hx,
    H.P.ZIn_apply hχ (H.on_face hz) hx,H.P.ZIn_apply hχ (H.on_face hz) hx]
  exact H.d.k_coordinates hχ (H.mem hz).1 hx _ _

theorem kP_smooth : Smooth s H.kP := by
  intro i j z hz
  let ρ := chartAt E (H.x z)
  have hx : H.x z ∈ ρ.source := mem_chart_source E (H.x z)
  have hρ : ρ ∈ maximalAtlas S ∞ M := chart_mem_maximalAtlas (H.x z)
  have hK := H.d.kPIn_ext hρ (H.mem hz) hx
  have hc := (hK.comp (f := H.P.ΦIn ρ) (x := z) (H.P.smooth_ΦIn hρ (H.on_face hz) hx) hz
    (H.P.maps ρ)).regular hz
  have hZ := (H.P.smooth_ZIn hρ (H.on_face hz) hx).regular hz
  refine ((hc.clm_apply (hZ.clm_apply (contDiffWithinAt_const (c := basis (j 0))))).clm_apply
    (hZ.clm_apply (contDiffWithinAt_const (c := basis (j 1))))).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [H.P.near (H.on_face hz) hx] with y hy
  rw [Tensor.components_eq_evaluate,Subsingleton.elim (basis.dualBasis ∘ i) Fin.elim0]
  exact (value_two _ _).trans (kP_chart H hρ hy.1.1 hy.2 _ _)

theorem Controlled.congr {f g : Base → ℝ} (h : Controlled s f b) (he : EqOn f g W) :
    Controlled s g b := by
  constructor
  · intro t ht
    have hh : (fun y => g (t,y)) = (fun y => f (t,y)) := funext fun _ => (he (ClosedData.mem ht)).symm
    rw [hh]
    exact h.half t ht
  · obtain ⟨m,hm,hi,hu,ha⟩ := h.bulk
    refine ⟨m,hm,hi,hu,?_⟩
    filter_upwards [ha,ae_restrict_mem measurableSet_Icc] with t ht ht'
    have hh : (fun y => g (t,y)) = (fun y => f (t,y)) := funext fun _ => (he (ClosedData.mem ht')).symm
    rwa [hh]

namespace Assumptions
variable {H} {P : Planar.Geometry K s} (h : Assumptions H P η)
include h

theorem controlled_first {F : SlabField 0 1} (hf : Smooth s F)
    (hb : P.energy F ≤ ENNReal.ofReal (K*η)) (i : Pair) :
    Controlled s (first H F i) (positiveCost K * η) := by
  refine (controlled_entry P h.eta.1 hf (by decide) hb
    (Fin.append (Fin.elim0 : Word 0) (fun _ : Fin 1 => i))).congr ?_
  intro z hz
  change Sharp.Frame.components (P.e z.1 z.2) 0 1 (F z)
    (Fin.append (Fin.elim0 : Word 0) (fun _ : Fin 1 => i)) = _
  rw [Sharp.Frame.components_append]
  exact h.first_eq hz i

theorem controlled_second {F : SlabField 0 2} (hf : Smooth s F)
    (hb : P.energy F ≤ ENNReal.ofReal (K*η)) (i j : Pair) :
    Controlled s (second H F i j) (positiveCost K * η) := by
  refine (controlled_entry P h.eta.1 hf (by decide) hb
    (Fin.append (Fin.elim0 : Word 0) ![i,j])).congr ?_
  intro z hz
  change Sharp.Frame.components (P.e z.1 z.2) 0 2 (F z)
    (Fin.append (Fin.elim0 : Word 0) ![i,j]) = _
  rw [Sharp.Frame.components_append]
  exact h.second_eq hz i j

theorem controls : Controls H (positiveCost K * η) := by
  have hk : P.energy H.χ + P.energy H.kP + P.energy H.kappa ≤ ENNReal.ofReal (K*η) :=
    (le_trans le_self_add le_self_add).trans h.main
  have ht := le_self_add.trans hk
  exact ⟨h.controlled_second (chi_smooth H) (le_self_add.trans ht),
    h.controlled_second (kP_smooth H) (le_add_self.trans ht),
    h.controlled_first (kappa_smooth H) (le_add_self.trans hk),
    h.controlled_first H.kappaBar_smooth (le_add_self.trans h.torsion),
    h.controlled_first H.zeta_smooth (le_self_add.trans h.torsion)⟩

end Assumptions
end Curvature.Optical.CutTrace
