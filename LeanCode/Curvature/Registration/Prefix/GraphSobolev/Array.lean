import Curvature.Registration.Prefix.GraphSobolev.Ball
import Curvature.Registration.Prefix.GraphSobolev.Basis

/-!
# Arrays on the registered past graph

The full smooth graph extends beyond the closed integration ball.
This gives a single classical array on the larger domain. Its Hilbert
tuple derivative has exactly the graph gradient norm used in the
scalar energy estimate.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open Curvature.ScalarRegion
open Family.Energy (graphForm)
local notation "L" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)

namespace Family.Base
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {ι : Type*} [Fintype ι] (z : ι → I.cap.R.M → ℝ)
    {x : X}

def graphValues (x : X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun m => z m (I.graphPoint x))

theorem graphValues_norm (x : X) :
    ‖I.graphValues z x‖ = arrayLength (fun m => z m (I.graphPoint x)) := by
  rw [EuclideanSpace.norm_eq,ScalarRegion.arrayLength]
  simp only [graphValues,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]

theorem graphValues_size (p : ℝ≥0∞) :
    eLpNorm (fun x => arrayLength (fun m => z m (I.graphPoint x))) p I.cut.graphVolume =
      eLpNorm (I.graphValues z) p I.cut.graphVolume := by
  rw [← eLpNorm_norm (I.graphValues z)]
  simp_rw [I.graphValues_norm]

theorem graphPoint_smooth : ContMDiffOn S L ∞ I.graphPoint (ball 0 F.RV) := by
  have hm : MapsTo I.cut.graph (ball (0:X) F.RV) SpatialCap.slab :=
    fun _ hx => I.G.domain_sub (I.G.graph_mem ((mem_ball_zero_iff.mp hx).trans F.margin))
  have hs : ContDiffOn ℝ ∞ I.cut.graph (ball 0 F.RV) :=
    (I.G.height_smooth.mono (ball_subset_ball F.margin.le)).prodMk contDiffOn_id
  exact I.cap.R.Y_smooth.comp (contMDiffOn_iff_contDiffOn.mpr hs) hm

variable (hz : ∀ i, SmoothScalar L (z i))
include hz

theorem graphValues_smooth : ContDiffOn ℝ ∞ (I.graphValues z) (ball 0 F.RV) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  exact contMDiffOn_iff_contDiffOn.mp
    ((Coarea.scalar_contMDiff (hz i)).comp_contMDiffOn I.graphPoint_smooth)

theorem graphValues_derivative (hx : x ∈ I.cut.B) (v : X) (m : ι) :
    fderiv ℝ (I.graphValues z) x v m = fderiv ℝ (z m ∘ I.graphPoint) x v := by
  have hd := ((I.graphValues_smooth z hz).contDiffAt
    (isOpen_ball.mem_nhds (ball_subset_ball F.outer.le hx))).differentiableAt (by simp)
  let proj := EuclideanSpace.proj (𝕜 := ℝ) m
  have h := fderiv_comp x (proj.differentiableAt (x := I.graphValues z x)) hd
  rw [proj.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

theorem graphValues_gradient (hx : x ∈ I.cut.B) :
    MetricNorm.lengthSq (graphForm I.cut x) (fderiv ℝ (I.graphValues z) x) =
      ∑ m, graphForm I.cut x (I.graphGrad z m x) (I.graphGrad z m x) := by
  obtain ⟨b,hb,he⟩ := I.graph_gradient_sq z hx
  rw [MetricNorm.lengthSq_frame (e := ⇑b) hb,he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [I.graphValues_derivative z hz hx,Real.norm_eq_abs,sq_abs]

theorem graph_size :
    MetricNorm.size (graphForm I.cut) I.cut.B (I.graphValues z) (fderiv ℝ (I.graphValues z)) =
      ScalarRegion.Energy.rootSize I.cut.graphVolume (fun x => ∑ m, (z m (I.graphPoint x)) ^ 2) +
      ScalarRegion.Energy.rootSize I.cut.graphVolume (fun x => ∑ m,
        graphForm I.cut x (I.graphGrad z m x) (I.graphGrad z m x)) := by
  rw [MetricNorm.size,I.graph_volume_eq,← I.graphValues_size z]
  refine congrArg₂ (· + · : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) rfl (eLpNorm_congr_ae ?_)
  filter_upwards [I.graph_sobolev_ae] with x hx using
    congrArg Real.sqrt (I.graphValues_gradient z hz hx)

theorem graph_estimate :
    MetricNorm.size (graphForm I.cut) I.cut.B (I.graphValues z) (fderiv ℝ (I.graphValues z)) < ⊤ ∧
    eLpNorm (I.graphValues z) 6 I.cut.graphVolume ≤
      ENNReal.ofReal (GraphSobolev.constant F) *
        MetricNorm.size (graphForm I.cut) I.cut.B (I.graphValues z) (fderiv ℝ (I.graphValues z)) := by
  have h := GraphSobolev.metric_bound (F := F)
    (fun _ hx => I.graph_symm hx) (fun _ hx => I.graph_comparable hx)
    I.graph_continuous ((I.graphValues_smooth z hz).of_le (by simp))
  rw [show ball (0:X) F.RU = I.cut.B from rfl,I.graph_volume_eq] at h
  exact h

theorem graph_sobolev :
    eLpNorm (fun x => arrayLength (fun m => z m (I.graphPoint x))) 6 I.cut.graphVolume ≤
      ENNReal.ofReal (GraphSobolev.constant F) * I.inputNorm z := by
  rw [I.graphValues_size z]
  refine (I.graph_estimate z hz).2.trans (mul_le_mul_right ?_ _)
  rw [I.graph_size z hz]
  exact le_self_add

end Family.Base
end Curvature.Registration
