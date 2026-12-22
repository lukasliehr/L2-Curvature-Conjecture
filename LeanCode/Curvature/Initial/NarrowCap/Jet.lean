import Curvature.Initial.Rectangular.Basic
import Curvature.Initial.PhaseExponential

/-!
# Ordered rectangular partials of products and exponentials

For `st:initial-coercivity:narrow-cap`, dropping the head of the
list either leaves the original function or takes one derivative
in that variable. Thus each product rule acts on a shorter list.
No interchange of partials, joint differentiability, or measurable
choice of derivative fields is needed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.NarrowCap
open Rectangular (Point box region Partial Controlled)

/-- All sublists are differentiated in the order of the list. -/
def Good (l L R : ℝ) : List (Fin 3) → ℝ → (Point → ℂ) → Prop
  | [], A, f => Controlled l L R A f
  | i::s, A, f => Good l L R s A f ∧ ∃ g, Partial l L R i f g ∧ Good l L R s A g

namespace Good

variable {l L R A B : ℝ} {s : List (Fin 3)} {f g : Point → ℂ}

theorem iff_bounds : Good l L R [2,1,0] A f ↔ Nonempty (Rectangular.Bounds l L R A f) := by
  constructor
  · rintro ⟨⟨⟨hf,r,hr,br⟩,u,hu,bu,t,ht,bt⟩,v,hv,⟨bv,w,hw,bw⟩,z,hz,bz,q,hq,bq⟩
    exact ⟨⟨r,u,v,t,w,z,q,hr,hu,hv,ht,hw,hz,hq,hf,br,bu,bv,bt,bw,bz,bq⟩⟩
  rintro ⟨a⟩
  exact ⟨⟨⟨a.value,a.r,a.dr,a.br⟩,a.z₁,a.dz₁,a.bz₁,a.rz₁,a.drz₁,a.brz₁⟩,
    a.z₂,a.dz₂,⟨a.bz₂,a.rz₂,a.drz₂,a.brz₂⟩,a.z₁z₂,a.dz₁z₂,a.bz₁z₂,
    a.rz₁z₂,a.drz₁z₂,a.brz₁z₂⟩

theorem mono (hf : Good l L R s A f) (h : A ≤ B) : Good l L R s B f := by
  induction s generalizing f with
  | nil =>
    rw [Good] at hf ⊢
    exact ⟨hf.continuous,fun u hu => (hf.bound u hu).trans h⟩
  | cons i s ih =>
    rw [Good] at hf ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    exact ⟨ih ha,r,hr,ih hb⟩

theorem congr (hf : Good l L R s A f) (he : EqOn f g (box l L R)) :
    Good l L R s A g := by
  induction s with
  | nil =>
    rw [Good] at hf ⊢
    exact ⟨hf.continuous.congr he.symm,fun u hu => by rw [← he hu]; exact hf.bound u hu⟩
  | cons i s ih =>
    rw [Good] at hf ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    refine ⟨ih ha,r,fun u hu => ?_,hb⟩
    have hc : Continuous (fun t : ℝ => u + t • Rectangular.axis i) := by fun_prop
    have ho : IsOpen (region l L R) := isOpen_Ioo.prod isOpen_ball
    have hn : u + (0:ℝ) • Rectangular.axis i ∈ region l L R := by simpa
    refine (hr u hu).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hn)] with t ht
    exact (he ⟨Ioo_subset_Icc_self ht.1,ball_subset_closedBall ht.2⟩).symm

theorem zero (s : List (Fin 3)) : Good l L R s 0 (fun _ => 0) := by
  induction s with
  | nil => exact ⟨continuousOn_const,fun _ _ => norm_zero.le⟩
  | cons i s ih => exact ⟨ih,fun _ => 0,fun _ _ => hasDerivAt_const _ _,ih⟩

theorem add (hf : Good l L R s A f) (hg : Good l L R s B g) :
    Good l L R s (A+B) (fun u => f u + g u) := by
  induction s generalizing f g with
  | nil =>
    rw [Good] at hf hg ⊢
    exact ⟨hf.continuous.add hg.continuous,fun u hu =>
      (norm_add_le ..).trans (add_le_add (hf.bound u hu) (hg.bound u hu))⟩
  | cons i s ih =>
    rw [Good] at hf hg ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    obtain ⟨hc,t,ht,hd⟩ := hg
    exact ⟨ih ha hc,_,fun u hu => (hr u hu).add (ht u hu),ih hb hd⟩

theorem mul (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : Good l L R s A f) (hg : Good l L R s B g) :
    Good l L R s (2^s.length * (A*B)) (fun u => f u * g u) := by
  induction s generalizing f g with
  | nil =>
    rw [Good] at hf hg ⊢
    refine ⟨hf.continuous.mul hg.continuous,fun u hu => ?_⟩
    rw [norm_mul,List.length_nil,pow_zero,one_mul]
    exact mul_le_mul (hf.bound u hu) (hg.bound u hu) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.bound u hu))
  | cons i s ih =>
    rw [Good] at hf hg ⊢
    obtain ⟨ha,r,hr,hb⟩ := hf
    obtain ⟨hc,t,ht,hd⟩ := hg
    have he : 2^(i::s).length * (A*B) = 2^s.length*(A*B) + 2^s.length*(A*B) := by
      rw [List.length_cons,pow_succ]; ring
    rw [he]
    refine ⟨(ih ha hc).mono (le_add_of_nonneg_right (by positivity)),
      (fun u => r u * g u + f u * t u),?_,(ih hb hc).add (ih ha hd)⟩
    intro u hu
    simpa only [zero_smul,add_zero] using! (hr u hu).mul (ht u hu)

end Good
end Curvature.Initial.NarrowCap
