import Curvature.Einstein.ConeUniqueness.Reflect
import Curvature.Einstein.ConeSpeed.Speed
import Curvature.Einstein.IterationSetting.Tensor

/-!
# The reflected hyperbolic system on a cone

For `st:a3-end-wave:cones`, incorporate an arbitrary continuous linear
lower term acting on the value and all four first derivatives. The
time coefficient is unchanged, and the same sign multiplies both the
spatial coefficients and the lower term. The speed estimate is local
at a single metric value.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cone
open Wave (Eucl Point)
open Sobolev (axis)

open Frozen (State)
open Matrix (mulVec)

namespace Data

variable (K : Data) {q : ℕ} {D : Set X} {g : X → Sym 4} {B : X → Lower q}

/-- It suffices to bound the null velocities of the principal metric. -/
def Speed (g : X → Sym 4) : Prop :=
  ∀ x ∈ K.closed, ∀ u : Eucl 3,
    dotProduct (prepend 1 u.ofLp) ((g x).val.mulVec (prepend 1 u.ofLp)) = 0 → ‖u‖ ≤ K.speed

def system (g : X → Sym 4) (B : X → Lower q) : Wave.System 3 (5*q) where
  A₀ p := Frozen.A₀ q (g (K.reflect p)).val
  A j p := K.sign • Frozen.A q (g (K.reflect p)).val j
  B p := K.sign • (Frozen.B q - (encode q).comp ((B (K.reflect p)).comp (read q)))

theorem system_regular (hT : 0 < K.height) (hs : K.closed ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D regular) (hB : ContinuousOn B D) :
    (K.system g B).RegularOn K.height K.forward := by
  have hm : ContDiffOn ℝ ∞ (fun x => (g x).val) D :=
    (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.contDiff.comp_contDiffOn hg
  have hf : ContDiffOn ℝ ∞ (fun x => Frozen.A₀ q (g x).val) D :=
    (Frozen.A₀_smooth q).comp hm hd
  have ha (j) : ContDiffOn ℝ ∞ (fun x => K.sign • Frozen.A q (g x).val j) D :=
    (contDiffOn_const (c := K.sign)).smul ((Frozen.A_smooth q j).comp hm hd)
  have hc : ContinuousOn (fun x => K.sign • (Frozen.B q - (encode q).comp ((B x).comp (read q)))) D :=
    (continuousOn_const (c := K.sign)).smul (continuousOn_const.sub
      (continuousOn_const.clm_comp (hB.clm_comp continuousOn_const)))
  exact ⟨hT,K.relative_open,K.reflected_regular hT hs hf,fun j => K.reflected_regular hT hs (ha j),
    hc.comp K.reflect.continuous.continuousOn (K.maps hs),fun _ _ => Frozen.A₀_selfAdjoint _ (symm _),
    fun j _ _ => (IsSelfAdjoint.all K.sign).smul (Frozen.A_selfAdjoint q _ j)⟩

theorem system_positive (B : X → Lower q) (ha : MapsTo g K.closed admissible)
    {p : Point 3} (hp : p ∈ K.forward) : (K.system g B).PositiveAt p := by
  intro u hu
  exact (mul_pos (Frozen.leastTime_pos (ha (K.reflect_maps (K.forward_subset hp))))
    (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le (Frozen.time_bounds q _ u).1

theorem system_speed (B : X → Lower q) (ha : MapsTo g K.closed admissible) (hv : K.Speed g)
    {p : Point 3} (hp : p ∈ K.forward) : (K.system g B).SpeedAt K.speed p := by
  have hx := K.reflect_maps (K.forward_subset hp)
  have h := Frozen.speedAt_of_bound (ha hx) (hv _ hx) q (p := p)
    (g := fun w => (g (K.reflect w)).val) rfl
  refine ⟨K.speed_pos.le,?_⟩
  intro w hw u
  have hw' : ‖K.sign • w‖ = 1 := by rw [norm_smul,hw,Real.norm_eq_abs,K.abs_sign,mul_one]
  have hw := h.2 _ hw' u
  simp only [system,smul_apply,real_inner_smul_right]
  simpa only [Frozen.system,PiLp.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm K.sign] using hw

variable {u : X → Eucl q}

theorem system_solves (hT : 0 < K.height) (hs : K.closed ⊆ D)
    (hu : UniqueDiffOn ℝ D) (hc : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ ∞ u D)
    (he : ∀ x ∈ D, waveOp D g u x = B x (inputs D u x)) :
    (K.system g B).Solves K.height K.forward (state D u ∘ K.reflect) 0 := by
  intro p hp
  have hx := K.maps hs hp
  have hw := first_order hu hc hf g hx
  rw [he _ hx,Frozen.firstOrder] at hw
  have hh : read q (state D u (K.reflect p)) = inputs D u (K.reflect p) := read_store _
  have h := state_smooth hu hf
  simp only [system,K.time_derivative hT hs h hp,K.space_derivative hT hs h _ hp,
    Function.comp_apply,map_smul,smul_apply,sub_apply,ContinuousLinearMap.comp_apply,hh,
    Pi.zero_apply,← Finset.smul_sum,← smul_add]
  rw [← add_sub_assoc,sub_eq_zero.mpr hw,smul_zero]

end Data
end Curvature.Einstein.Cone
