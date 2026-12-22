import Curvature.Optical.SectionCurl.Commutator.Variation

/-!
# Vector commutator and the rotation of a parallel pair

For `st:alignment:commutator` the derivative direction in the
spatial gradient is a lower slot. The vector output is an upper
slot, with the opposite action. Pairing with the section metric
gives the same curl term as for the lowered one-form.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Chart (Form)

def timeVector (J : Time.Domain) (γ : Base → Form X) (V : Base → X) (z : Base) :=
  D J T V z + A J γ z (V z)

def gradVector (J : Time.Domain) (γ : Base → Form X) (V : Base → X) (z : Base) (a : X) :=
  D J (Z a) V z + Γ γ z a (V z)

def rotation (J : Time.Domain) (γ : Base → Form X) (V W : Base → X) (a : X) (z : Base) :=
  γ z (gradVector J γ V z a) (W z)

variable {J : Time.Domain} {γ : Base → Form X} {V W : Base → X} {z : Base}

namespace Metric
variable (h : Metric J γ)
include h

theorem timeVector_smooth (hV : ContDiffOn ℝ ∞ V (strip J)) :
    ContDiffOn ℝ ∞ (timeVector J γ V) (strip J) :=
  (D_smooth T hV).add (h.A_smooth.clm_apply hV)

theorem gradVector_smooth (hV : ContDiffOn ℝ ∞ V (strip J)) (a : X) :
    ContDiffOn ℝ ∞ (fun q => gradVector J γ V q a) (strip J) :=
  (D_smooth (Z a) hV).add ((h.Γ_smooth.clm_apply contDiffOn_const).clm_apply hV)

theorem D_gradVector (hV : ContDiffOn ℝ ∞ V (strip J)) (hz : z ∈ strip J) (a : X) :
    D J T (fun q => gradVector J γ V q a) z =
      D J T (D J (Z a) V) z + (B J γ z a (V z) + Γ γ z a (D J T V z)) := by
  have hc := h.Γ_smooth.clm_apply (contDiffOn_const (c := a))
  simp only [gradVector]
  rw [D_add T hz (D_smooth _ hV) (hc.clm_apply hV),D_apply T hz hc hV,
    D_eval T hz h.Γ_smooth]
  rfl

theorem D_timeVector (hV : ContDiffOn ℝ ∞ V (strip J)) (hz : z ∈ strip J) (a : X) :
    D J (Z a) (timeVector J γ V) z =
      D J (Z a) (D J T V) z + (D J (Z a) (A J γ) z (V z) + A J γ z (D J (Z a) V z)) := by
  unfold timeVector
  rw [D_add _ hz (D_smooth _ hV) (h.A_smooth.clm_apply hV),D_apply _ hz h.A_smooth hV]

theorem vector_difference (hV : ContDiffOn ℝ ∞ V (strip J)) (hz : z ∈ strip J) (a : X) :
    timeVector J γ (fun q => gradVector J γ V q a) z -
      gradVector J γ (timeVector J γ V) z a = B J γ z a (V z) - nablaA J γ z a (V z) := by
  conv_lhs => rhs; unfold gradVector
  rw [timeVector,h.D_gradVector hV hz,
    h.D_timeVector hV hz,mixed hV hz T]
  simp only [gradVector,timeVector,nablaA,map_add]
  abel

theorem vector_pair (hV : ContDiffOn ℝ ∞ V (strip J)) (hz : z ∈ strip J) (a b : X) :
    γ z (timeVector J γ (fun q => gradVector J γ V q a) z -
      gradVector J γ (timeVector J γ V) z a) b =
      nablaK J γ z (V z) a b - nablaK J γ z b a (V z) := by
  rw [h.vector_difference hV hz,map_sub,sub_apply,h.variation hz,h.nablaA_pair hz]
  abel

theorem vector (hV : ContDiffOn ℝ ∞ V (strip J)) (hz : z ∈ strip J) (a b : X) :
    γ z (timeVector J γ (fun q => gradVector J γ V q a) z -
      gradVector J γ V z (A J γ z a) - gradVector J γ (timeVector J γ V) z a) b =
      -(γ z (gradVector J γ V z (A J γ z a)) b) +
        (nablaK J γ z (V z) a b - nablaK J γ z b a (V z)) := by
  rw [sub_right_comm,map_sub _ _ (gradVector J γ V z (A J γ z a)),sub_apply,
    h.vector_pair hV hz]
  abel

theorem metric_pair (hV : ContDiffOn ℝ ∞ V (strip J)) (hW : ContDiffOn ℝ ∞ W (strip J))
    (hz : z ∈ strip J) :
    D J T (fun q => γ q (V q) (W q)) z =
      γ z (timeVector J γ V z) (W z) + γ z (V z) (timeVector J γ W z) := by
  rw [D_bilinear T hz h.smooth hV hW,h.compatible_time hz]
  simp only [timeVector,map_add,add_apply]
  abel

theorem rotation_derivative (hV : ContDiffOn ℝ ∞ V (strip J))
    (hW : ContDiffOn ℝ ∞ W (strip J))
    (hp : ∀ q ∈ strip J, timeVector J γ V q = 0)
    (hq : ∀ q ∈ strip J, timeVector J γ W q = 0)
    (hz : z ∈ strip J) (a : X) :
    HasDerivWithinAt (fun t => rotation J γ V W a (t,z.2))
      (nablaK J γ z (V z) a (W z) - nablaK J γ z (W z) a (V z)) J.carrier z.1 := by
  have hg := h.gradVector_smooth hV a
  have he : ContDiffOn ℝ ∞ (rotation J γ V W a) (strip J) :=
    (h.smooth.clm_apply hg).clm_apply hW
  have h₀ : gradVector J γ (timeVector J γ V) z a = 0 := by
    rw [gradVector,D_congr (Z a) hz (g := fun _ => 0) hp,D_const,hp _ hz,map_zero,add_zero]
  have hv := h.vector_pair hV hz a (W z)
  rw [h₀,sub_zero] at hv
  have hr : D J T (rotation J γ V W a) z =
      nablaK J γ z (V z) a (W z) - nablaK J γ z (W z) a (V z) := by
    unfold rotation
    rw [h.metric_pair hg hW hz,hq _ hz,map_zero,add_zero,hv]
  rw [← hr]
  exact D_time he hz

end Metric
end Curvature.Optical.SectionCurl.Commutator
