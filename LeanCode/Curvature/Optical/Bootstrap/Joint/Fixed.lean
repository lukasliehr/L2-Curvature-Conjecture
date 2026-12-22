import Curvature.Optical.Bootstrap.Joint.Fixed.Rays
import Curvature.Optical.Bootstrap.Joint.Fixed.Regular
import Curvature.Optical.Bootstrap.Joint.Path
import Curvature.Optical.Bootstrap.Joint.Operator.Iteration

/-!
# From a transport equation to the fixed point and its continuous path

Step 4 of `st:fd112-2:mass`. The two primitives and the constant
initial field determine the trace at every time. The known part
has finite mixed norm before the iteration. The last Fourier
estimate uses the mixed bound on the actual input only once
that bound has been proved.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.Joint

open Sharp (X Cutoff slab primitive)
open Heat (Profiles)
open Planar.Euclidean (Output)
open Planar.Bands (realFourier_congr)
open Resolvent (Slab mixed mixed_toLp)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem fixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u f g : PlaneEvent → V}
    (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) (hw : Hodge.WeakTime s u (f+g))
    (hi : Path s (capPath u)) (hf : Output s f) (hg : Output s g) :
    Path s u ∧ u =ᵐ[slab s] capPath u + primitive s f + primitive s g ∧
      A.besov u ≤ A.besov (capPath u) + A.besov (primitive s f) + A.besov (primitive s g) := by
  have hp := output_path A.duration hf
  have hq := output_path A.duration hg
  have hb := fixed_slab A.duration hu hw hf hg
  refine ⟨((hi.add hp).add hq).congr_rays ?_,hb,?_⟩
  · exact (fixed_rays A.duration hu hw hf hg).mono fun _ he t => (he t).symm
  exact (realFourier_congr C ⊤ hb).trans_le
    (((hi.add hp).besov_add C hq).trans (add_le_add (hi.besov_add C hp) le_rfl))

theorem fixed_response {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u f : PlaneEvent → V} {g : System s → PlaneEvent → V}
    {x : System s} {B L : ℝ≥0∞}
    (hu : ContDiffOn ℝ ∞ u (Planar.strip s)) (hw : Hodge.WeakTime s u (f + g x))
    (hi : Path s (capPath u)) (hf : Estimate C s f B) (hg : Response C s g L)
    (hm : MemLp u 2 (slab s)) :
    ∃ b : Slab s V, hm.toLp u = b + hg.op x ∧
      mixed C s b ≤ A.besov (capPath u) + B ∧ Path s u ∧
      (size C x < ⊤ → A.besov u ≤ A.besov (capPath u) + B + L * size C x) := by
  obtain ⟨hp,he,hb⟩ := fixed A hu hw hi hf.output (hg.output x)
  have hk := hi.add hf.path
  refine ⟨hk.mem.toLp _,?_,?_,hp,fun hx => hb.trans
    (add_le_add (add_le_add le_rfl hf.bound) (hg.fourier x hx))⟩
  · apply Lp.ext
    exact hm.coeFn_toLp.trans (he.trans
      ((hk.mem.coeFn_toLp.add (hg.op_ae x)).symm.trans (Lp.coeFn_add _ _).symm))
  rw [mixed_toLp C hk.mem]
  exact (hk.mixed_le C A.family.time).trans
    ((hi.besov_add C hf.path).trans (add_le_add le_rfl hf.bound))

end Curvature.Optical.Bootstrap.Joint
