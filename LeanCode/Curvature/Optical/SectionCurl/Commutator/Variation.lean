import Curvature.Optical.SectionCurl.Commutator.Metric

/-!
# Variation of the spatial Levi-Civita connection

For `st:alignment:commutator` differentiate metric compatibility on
the actual interval, then polarize the result using torsion freeness.
The same computation with one raised slot gives the spatial derivative
of the time connection matrix.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SectionCurl.Commutator

open Sharp (X)
open Sharp.Frame (basis)
open Chart (Form Lin)

variable {J : Time.Domain} {γ : Base → Form X} {z : Base}

theorem D_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Time.Domain) (v : Base) (c : E) (z : Base) : D J v (fun _ => c) z = 0 := by
  simp only [D,fderivWithin_const_apply,zero_apply]

def nablaK (J : Time.Domain) (γ : Base → Form X) (z : Base) (a b c : X) :=
  D J (Z a) (K J γ) z b c -
    (K J γ z (Γ γ z a b) c + K J γ z b (Γ γ z a c))

def nablaA (J : Time.Domain) (γ : Base → Form X) (z : Base) (a b : X) :=
  D J (Z a) (A J γ) z b + Γ γ z a (A J γ z b) - A J γ z (Γ γ z a b)

namespace Metric
variable (h : Metric J γ)
include h

theorem nablaK_symm (hz : z ∈ strip J) (a b c : X) :
    nablaK J γ z a b c = nablaK J γ z a c b := by
  have he : EqOn (fun y => K J γ y b c) (fun y => K J γ y c b) (strip J) :=
    fun _ hy => h.K_symm hy _ _
  have hh := D_congr (Z a) hz he
  rw [D_eval₂ _ hz h.K_smooth,D_eval₂ _ hz h.K_smooth] at hh
  rw [nablaK,nablaK,hh,h.K_symm hz (Γ γ z a b),h.K_symm hz b,add_comm
    (K J γ z c (Γ γ z a b))]

private theorem mixed_metric (hz : z ∈ strip J) (a b c : X) :
    D J T (fun y => D J (Z a) γ y b c) z = 2 * D J (Z a) (K J γ) z b c := by
  rw [D_eval₂ T hz (D_smooth _ h.smooth),mixed h.smooth hz]
  have he : D J (Z a) (K J γ) z = (1/2:ℝ) • D J (Z a) (D J T γ) z :=
    D_smul (Z a) hz _ (D_smooth _ h.smooth)
  rw [he,smul_apply,smul_apply,smul_eq_mul]
  ring

private theorem connection_term (hz : z ∈ strip J) (a b c : X) :
    D J T (fun y => γ y (Γ γ y a b) c) z =
      2 * K J γ z (Γ γ z a b) c + γ z (B J γ z a b) c := by
  have hf := (h.Γ_smooth.clm_apply (contDiffOn_const (c := a))).clm_apply
    (contDiffOn_const (c := b))
  rw [D_bilinear T hz h.smooth hf (contDiffOn_const (c := c)),D_const,
    map_zero,add_zero,D_eval₂ T hz h.Γ_smooth,D_metric_apply]
  rfl

theorem variation_pair (hz : z ∈ strip J) (a b c : X) :
    2 * nablaK J γ z a b c = γ z (B J γ z a b) c + γ z (B J γ z a c) b := by
  have he : EqOn (fun y => D J (Z a) γ y b c)
      (fun y => γ y (Γ γ y a b) c + γ y (Γ γ y a c) b) (strip J) := by
    intro y hy
    dsimp only
    rw [h.compatible_space hy,h.symm hy b]
  have hc (v w : X) : ContDiffOn ℝ ∞ (fun y => γ y (Γ γ y a v) w) (strip J) :=
    (h.smooth.clm_apply ((h.Γ_smooth.clm_apply contDiffOn_const).clm_apply
      contDiffOn_const)).clm_apply contDiffOn_const
  have hh := D_congr T hz he
  rw [h.mixed_metric hz,D_add T hz (hc b c) (hc c b),h.connection_term hz,
    h.connection_term hz,h.K_symm hz (Γ γ z a c)] at hh
  unfold nablaK
  linarith only [hh]

theorem variation (hz : z ∈ strip J) (a b c : X) :
    γ z (B J γ z a b) c =
      nablaK J γ z a b c + nablaK J γ z b a c - nablaK J γ z c a b := by
  have h₁ := h.variation_pair hz a b c
  have h₂ := h.variation_pair hz b a c
  have h₃ := h.variation_pair hz c a b
  rw [h.B_symm hz b a] at h₂
  rw [h.B_symm hz c a,h.B_symm hz c b] at h₃
  linarith only [h₁,h₂,h₃]

theorem variation_coord (hz : z ∈ strip J) (a b : X) (i : Fin 2) :
    basis.repr (B J γ z a b) i = ∑ j, (Chart.gram (γ z) basis)⁻¹ i j *
      (nablaK J γ z a b (basis j) + nablaK J γ z b a (basis j) -
       nablaK J γ z (basis j) a b) := by
  rw [(h.chart hz.1).coord_inverse_gram (mem_univ z.2)]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (h.variation hz _ _ _)

theorem variation_deriv (hz : z ∈ strip J) (a b : X) :
    HasDerivWithinAt (fun t => Γ γ (t,z.2) a b) (B J γ z a b) J.carrier z.1 := by
  rw [B,← D_eval₂ T hz h.Γ_smooth a b]
  exact D_time ((h.Γ_smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const) hz

theorem nablaA_pair (hz : z ∈ strip J) (a b c : X) :
    γ z (nablaA J γ z a b) c = nablaK J γ z a b c := by
  have he : EqOn (fun y => γ y (A J γ y b) c) (fun y => K J γ y b c) (strip J) :=
    fun _ hy => h.A_pair hy b c
  have hh := D_congr (Z a) hz he
  rw [D_bilinear _ hz h.smooth (h.A_smooth.clm_apply (contDiffOn_const (c := b)))
    (contDiffOn_const (c := c)),D_const,map_zero,add_zero,D_eval _ hz h.A_smooth,
    D_eval₂ _ hz h.K_smooth,h.compatible_space hz,h.A_pair hz] at hh
  rw [nablaA,map_sub,sub_apply,map_add,add_apply,h.A_pair hz,nablaK]
  linarith only [hh]

end Metric
end Curvature.Optical.SectionCurl.Commutator
