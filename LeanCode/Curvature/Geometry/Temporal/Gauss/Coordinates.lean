import Curvature.Geometry.NormalLapse.Extension
import Curvature.Hypersurface.Momentum

/-!
# An adapted open chart for a parametrized spacelike slice

For `st:fd010-1:normal-consequences`, work at a single time. In an
open representative of the ambient metric, add a real multiple of the
normal to the position of each nearby point of the leaf. The added
parameter serves only as a spatially adapted ambient coordinate.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Gauss
open Chart
open NormalFoliation (space time spaceL)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial position and the designated normal in ambient coordinates. -/
structure Data (f B : X → E) (g : E → Form E) (h : X → Form X)
    (U : Set X) (V : Set E) : Prop where
  dim : finrank ℝ E = finrank ℝ X + 1
  ambient : IsMetricOn g V
  spatial : IsMetricOn h U
  positive : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < h x v v
  image : MapsTo f U V
  position : ContDiffOn ℝ ∞ f U
  normal : ContDiffOn ℝ ∞ B U
  unit : ∀ x ∈ U, g (f x) (B x) (B x) = -1
  orthogonal : ∀ x ∈ U, ∀ u, g (f x) (B x) (fderiv ℝ f x u) = 0
  induced : ∀ x ∈ U, ∀ u v, h x u v =
    g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

def extend (f B : X → E) (z : ℝ × X) : E := f z.2 + z.1 • B z.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
@[simp] theorem extend_space (f B : X → E) (x : X) : extend f B (space x) = f x := by
  simp [space,extend]

def metric [FiniteDimensional ℝ X] (f B : X → E) (g : E → Form E) (z : ℝ × X) : Form (ℝ × X) :=
  pullForm (fderiv ℝ (extend f B) z) (g (extend f B z))

namespace Data

variable {f B : X → E} {g : E → Form E} {h : X → Form X} {U : Set X} {V : Set E}
    {x : X} (d : Data f B g h U V)

include d

theorem smooth : ContDiffOn ℝ ∞ (extend f B) (Prod.snd ⁻¹' U) :=
  (d.position.comp contDiffOn_snd (mapsTo_preimage _ _)).add
    (contDiffOn_fst.smul (d.normal.comp contDiffOn_snd (mapsTo_preimage _ _)))

theorem derivative (hx : x ∈ U) (v : ℝ × X) :
    fderiv ℝ (extend f B) (space x) v = fderiv ℝ f x v.2 + v.1 • B x := by
  let z := space x
  have hf := ((d.position.contDiffAt (d.spatial.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hb := ((d.normal.contDiffAt (d.spatial.isOpen.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hd := (hf.comp z (f := Prod.snd) hasFDerivAt_snd).add
    (hasFDerivAt_fst.smul (hb.comp z (f := Prod.snd) hasFDerivAt_snd))
  rw [show fderiv ℝ (extend f B) (space x) = _ from hd.fderiv]
  simp [z,space]

theorem time_deriv (hx : x ∈ U) :
    fderiv ℝ (extend f B) (space x) (time X) = B x := by
  simp [d.derivative hx,time]

theorem space_deriv (hx : x ∈ U) (v : X) :
    fderiv ℝ (extend f B) (space x) (space v) = fderiv ℝ f x v := by
  rw [d.derivative hx]
  simp [space]

variable [FiniteDimensional ℝ X]

theorem metric_zero (hx : x ∈ U) :
    metric f B g (space x) = NormalLapse.diagonalBlock (-1) (h x) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change g (extend f B (space x)) (fderiv ℝ (extend f B) (space x) u)
    (fderiv ℝ (extend f B) (space x) v) = _
  rw [extend_space, d.derivative hx, d.derivative hx, NormalLapse.diagonalBlock_apply,
    map_add (g _),add_apply,map_smul (g _),smul_apply, map_add,map_add,map_smul,map_smul,
    d.ambient.symm _ (d.image hx) _ (B x),d.orthogonal _ hx,d.orthogonal _ hx,d.unit _ hx,
    d.induced _ hx]
  simp only [smul_eq_mul]
  ring

theorem metric_smooth :
    ContDiffOn ℝ ∞ (metric f B g) ((Prod.snd ⁻¹' U) ∩ extend f B ⁻¹' V) := by
  apply (Atlas.smooth_entries_iff (finBasis ℝ (ℝ × X))).mp
  intro i j
  have hd := (d.smooth.fderiv_of_isOpen (d.spatial.isOpen.preimage continuous_snd)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).mono
      (show (Prod.snd ⁻¹' U) ∩ extend f B ⁻¹' V ⊆ Prod.snd ⁻¹' U from inter_subset_left)
  have hc := d.ambient.smooth.comp (d.smooth.mono
    (show (Prod.snd ⁻¹' U) ∩ extend f B ⁻¹' V ⊆ Prod.snd ⁻¹' U from inter_subset_left))
    inter_subset_right
  exact (hc.clm_apply (hd.clm_apply contDiffOn_const)).clm_apply (hd.clm_apply contDiffOn_const)

theorem pullback (hx : x ∈ U) :
    ∃ W, space x ∈ W ∧ MetricPullbackOn (extend f B) (metric f B g) g W W V := by
  let D := (Prod.snd ⁻¹' U) ∩ extend f B ⁻¹' V
  have ho : IsOpen D := d.smooth.continuousOn.isOpen_inter_preimage
    (d.spatial.isOpen.preimage continuous_snd) d.ambient.isOpen
  have hz : space x ∈ D := ⟨hx,by rw [mem_preimage,extend_space]; exact d.image hx⟩
  have hi : (metric f B g (space x)).IsInvertible := by
    rw [d.metric_zero hx]
    exact NormalLapse.diagonal_invertible neg_one_lt_zero (d.spatial.invertible _ hx)
  have hs (z) (hz : z ∈ D) (u v) : metric f B g z u v = metric f B g z v u :=
    d.ambient.symm _ hz.2 _ _
  have hn := (d.metric_smooth.continuousOn.continuousAt (ho.mem_nhds hz)).eventually
    (Form.eventually_congruent hi (hs _ hz))
  obtain ⟨W,hw,hw',hx'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) hn)
  have he : W ⊆ D := hw.trans inter_subset_left
  exact ⟨W,hx',⟨hw',d.metric_smooth.mono he,fun z h => hs z (he h),fun _ h => (hw h).2.1⟩,
    d.ambient,d.smooth.mono (he.trans inter_subset_left),hw'.uniqueDiffOn,Subset.rfl,
    fun _ h => (he h).2,by rw [finrank_prod,finrank_self,d.dim,add_comm],fun _ _ _ _ => rfl⟩

end Data
end Curvature.Temporal.Gauss
