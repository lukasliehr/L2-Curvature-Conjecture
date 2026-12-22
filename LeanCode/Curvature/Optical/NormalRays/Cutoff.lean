import Curvature.Optical.NormalRays.Growth
import Curvature.Analysis.Partition

/-!
# A bounded extension of the Hamilton vector field

For `st:fd031-1:ray-existence` cut off only the momentum variable.
The new field is zero near zero momentum. Its momentum component
still satisfies the original growth inequality on all of state space.
-/

open Filter Metric Set
open scoped ContDiff Topology Real
noncomputable section

namespace Curvature.Optical.NormalData

open Angular (Space)

structure ShellCutoff (B : NormalBounds) where
  χ : Space → ℝ
  smooth : ContDiff ℝ ∞ χ
  range : ∀ p, χ p ∈ Icc 0 1
  support : ∀ p ∈ tsupport χ, p ≠ 0 ∧ ‖p‖ < 2*B.rPlus
  plateau : ∀ p, ‖p‖ ∈ Icc B.rMinus B.rPlus → χ p = 1

theorem shell_cutoff (B : NormalBounds) : Nonempty (ShellCutoff B) := by
  let K := {p : Space | ‖p‖ ∈ Icc B.rMinus B.rPlus}
  let U := momenta ∩ ball (0:Space) (2*B.rPlus)
  have hk : IsCompact K :=
    (isCompact_closedBall (0:Space) B.rPlus).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ hp => mem_closedBall_zero_iff.mpr hp.2)
  have hu : IsOpen U := momenta_open.inter isOpen_ball
  have hs : K ⊆ U := by
    intro p hp
    exact ⟨norm_pos_iff.mp (B.rMinus_pos.trans_le hp.1),
      mem_ball_zero_iff.mpr (hp.2.trans_lt (by linarith only [B.rPlus_pos]))⟩
  obtain ⟨χ,hχ,hr,_,ht,⟨_,_,hw,he⟩,_⟩ := euclidean_cutoff hk hu hs
  exact ⟨⟨χ,hχ,hr,fun p hp => ⟨(ht hp).1,mem_ball_zero_iff.mp (ht hp).2⟩,
    fun p hp => he p (hw hp)⟩⟩

namespace ShellCutoff

variable {B : NormalBounds} (c : ShellCutoff B) (D : NormalData B) (σ : Sign)
    {t : ℝ} (ht : t ∈ Icc 0 B.L)

def field (z : ℝ × State) := c.χ z.2.2 • D.field σ z

theorem smooth_field : Slab.Smooth (Icc 0 B.L) (c.field D σ) := by
  rintro ⟨r,x,p⟩ hz
  by_cases hp : p ∈ tsupport c.χ
  · obtain ⟨U,u,ho,hm,hu,he⟩ := D.field_germ σ hz.1 x (c.support p hp).1
    have hc : ContDiff ℝ ∞ (fun z : ℝ × State => c.χ z.2.2) :=
      c.smooth.comp (contDiff_snd.comp contDiff_snd)
    exact ⟨U,fun z => c.χ z.2.2 • u z,ho,hm,hc.contDiffOn.smul hu,
      he.mono fun z h => congrArg (c.χ z.2.2 • ·) h⟩
  have he : c.χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  have h : Continuous (fun z : ℝ × State => z.2.2) := continuous_snd.snd
  refine ⟨univ,fun _ => 0,isOpen_univ,mem_univ _,contDiffOn_const,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((h.continuousAt (x := (r,x,p))).eventually he)]
    with z hz'
  rw [field,show c.χ z.2.2 = 0 from hz',zero_smul]

def speed (B : NormalBounds) := max (B.upper / √B.lower) (B.κ * (2*B.rPlus))

theorem speed_nonneg (B : NormalBounds) : 0 ≤ speed B :=
  le_max_of_le_left (div_nonneg B.upper_positive.le (Real.sqrt_nonneg _))

theorem agrees (x p : Space) (hp : ‖p‖ ∈ Icc B.rMinus B.rPlus) :
    c.field D σ (t,x,p) = D.field σ (t,x,p) := by
  rw [field,c.plateau p hp,one_smul]

include ht

theorem bounds (x p : Space) : ‖c.field D σ (t,x,p)‖ ≤ speed B ∧
    ‖(c.field D σ (t,x,p)).2‖ ≤ B.κ * ‖p‖ := by
  by_cases hp : p ∈ tsupport c.χ
  · obtain ⟨hne,hr⟩ := c.support p hp
    have hl := c.range p
    have hu := D.Hp_bound σ ht x hne
    have hv := D.Hx_bound σ ht x hne
    have hk : ‖c.χ p‖ ≤ 1 := (Real.norm_of_nonneg hl.1).trans_le hl.2
    constructor
    · rw [field,norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hk).trans ?_
      rw [NormalData.field,Prod.norm_def,norm_neg]
      exact max_le_max hu (hv.trans (mul_le_mul_of_nonneg_left hr.le B.κ_nonneg))
    change ‖c.χ p • D.Hx σ t x p‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans hv
  rw [field,image_eq_zero_of_notMem_tsupport hp,zero_smul,Prod.snd_zero,norm_zero,norm_zero]
  exact ⟨speed_nonneg B,mul_nonneg B.κ_nonneg (norm_nonneg _)⟩

end ShellCutoff
end Curvature.Optical.NormalData
