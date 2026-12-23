import Curvature.Wave.Normal.Classical

/-!
# Affine changes of time in the normal wave equation

For `st:fd160-1:compact-wave`. The map `q ↦ s + εq` with `ε = ±1` sends an interval into the given
one. The pulled back metric has the same bounds, and since ε occurs twice in the temporal term,
the classical wave operator commutes with the change of time. The case `s = 0`, `ε = 1` is the
restriction to a subinterval.
-/

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Wave.Normal

/-- The map `q ↦ s + εq`, `ε = ±1`, sends `[a',b']` with `a' < b'` into `[a,b]`. -/
structure TimeMap (a' b' a b s ε : ℝ) : Prop where
  lt : a' < b'
  sign : ε * ε = 1
  maps : ∀ q ∈ Icc a' b', s + ε * q ∈ Icc a b

section Change

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b a' b' s ε : ℝ}
  {f : Point d → E} {W : Set (Point d)} {p : Point d}

/-- The change of time on spacetime. -/
def tau (s ε : ℝ) (p : Point d) : Point d := (s + ε * p.1,p.2)

theorem tau_smooth : ContDiff ℝ ∞ (tau s ε : Point d → Point d) := by
  unfold tau
  fun_prop

theorem tau_open (hW : IsOpen W) : IsOpen (tau s ε ⁻¹' W) := hW.preimage tau_smooth.continuous

/-- The change of time from s in the direction ε inverts the change `t ↦ ε(t-s)`. -/
theorem tau_inv (hε : ε * ε = 1) (p : Point d) : tau s ε (tau (-(ε * s)) ε p) = p := by
  refine Prod.ext ?_ rfl
  change s + ε * (-(ε * s) + ε * p.1) = p.1
  linear_combination (p.1 - s) * hε

theorem tau_inv' (hε : ε * ε = 1) (p : Point d) : tau (-(ε * s)) ε (tau s ε p) = p := by
  refine Prod.ext ?_ rfl
  change -(ε * s) + ε * (s + ε * p.1) = p.1
  linear_combination p.1 * hε

variable (h : TimeMap a' b' a b s ε)
include h

theorem TimeMap.mem (hp : p ∈ part a' b' (tau s ε ⁻¹' W)) : tau s ε p ∈ part a b W :=
  ⟨⟨h.maps _ hp.1.1,mem_univ _⟩,hp.2⟩

theorem TimeMap.smooth (hf : ContDiffOn ℝ ∞ f (part a b W)) :
    ContDiffOn ℝ ∞ (fun p => f (tau s ε p)) (part a' b' (tau s ε ⁻¹' W)) :=
  hf.comp tau_smooth.contDiffOn fun _ hp => h.mem hp

theorem TimeMap.smooth_strip (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p => f (tau s ε p)) (Icc a' b' ×ˢ univ) :=
  hf.comp tau_smooth.contDiffOn fun _ hp => ⟨h.maps _ hp.1,mem_univ _⟩

theorem TimeMap.timeD (hW : IsOpen W) (hf : DifferentiableOn ℝ f (part a b W))
    (hp : p ∈ part a' b' (tau s ε ⁻¹' W)) :
    timeD a' b' (fun p => f (tau s ε p)) p = ε • timeD a b f (tau s ε p) := by
  have h₁ := timeD_has hW hf (h.mem hp)
  have h₂ : HasDerivWithinAt (fun q => s + ε * q) ε (Icc a' b') p.1 := by
    simpa using (((hasDerivAt_id p.1).const_mul ε).const_add s).hasDerivWithinAt
  exact (HasDerivWithinAt.scomp (t' := Icc a b) p.1 h₁ h₂ h.maps).derivWithin
    (uniqueDiffOn_Icc h.lt _ hp.1.1)

end Change

theorem TimeMap.restrict {a b a' b' : ℝ} (h : a' < b') (h' : Icc a' b' ⊆ Icc a b) :
    TimeMap a' b' a b 0 1 := ⟨h,one_mul 1,fun q hq => by simpa using h' hq⟩

theorem tau_restrict {d : ℕ} (p : Point d) : tau 0 1 p = p :=
  Prod.ext (by simp [tau]) rfl

namespace NormalMetric

variable {a b a' b' s ε Λ : ℝ} (N : NormalMetric a b Λ) (h : TimeMap a' b' a b s ε)
  {W : Set (Point 3)} {p : Point 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Point 3 → E}

/-- The metric in the time `q` with `t = s + εq`. -/
def pull : NormalMetric a' b' Λ where
  n p := N.n (tau s ε p)
  g p := N.g (tau s ε p)
  lt := h.lt
  one_le := N.one_le
  smooth_n := h.smooth_strip N.smooth_n
  smooth_g := h.smooth_strip N.smooth_g
  lapse hp := N.lapse ⟨h.maps _ hp.1,mem_univ _⟩
  symm hp := N.symm ⟨h.maps _ hp.1,mem_univ _⟩
  bounds hp := N.bounds ⟨h.maps _ hp.1,mem_univ _⟩

theorem pull_apply (p : Point 3) : (N.pull h).n p = N.n (tau s ε p) ∧
    (N.pull h).g p = N.g (tau s ε p) ∧ (N.pull h).ρ p = N.ρ (tau s ε p) ∧
    (N.pull h).μ p = N.μ (tau s ε p) ∧ (N.pull h).h p = N.h (tau s ε p) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The wave operator commutes with the change of time. -/
theorem pull_wave (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u (part a b W))
    (hp : p ∈ part a' b' (tau s ε ⁻¹' W)) :
    (N.pull h).wave (fun q => u (tau s ε q)) p = N.wave u (tau s ε p) := by
  have h₁ : EqOn (fun q => (N.pull h).μ q • timeD a' b' (fun q => u (tau s ε q)) q)
      (fun q => ε • (fun z => N.μ z • timeD a b u z) (tau s ε q)) (part a' b' (tau s ε ⁻¹' W)) :=
    fun q hq => by
      change N.μ (tau s ε q) • timeD a' b' (fun q => u (tau s ε q)) q = _
      rw [h.timeD hW (hu.differentiableOn (by simp)) hq,smul_comm]
  have h₂ : ContDiffOn ℝ ∞ (fun z => N.μ z • timeD a b u z) (part a b W) :=
    (N.smooth_μ.mono inter_subset_left).smul (smooth_timeD N.lt hW hu)
  have h₃ : timeD a' b' (fun q => (N.pull h).μ q • timeD a' b' (fun q => u (tau s ε q)) q) p =
      timeD a b (fun z => N.μ z • timeD a b u z) (tau s ε p) := by
    rw [timeD_congr (tau_open hW) hp h₁]
    refine (timeD_clm h.lt (tau_open hW) hp ((h.smooth h₂).differentiableOn (by simp))
      (ε • ContinuousLinearMap.id ℝ E)).trans ?_
    rw [h.timeD hW (h₂.differentiableOn (by simp)) hp]
    simp [smul_smul,h.sign]
  unfold wave flow
  rw [h₃]
  rfl

end NormalMetric

/-- Restriction of within-strip derivatives to a subinterval. -/
theorem timeD_restrict {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b a' b' : ℝ} {f : Point d → E} {W : Set (Point d)} {p : Point d} (h : a' < b')
    (h' : Icc a' b' ⊆ Icc a b) (hW : IsOpen W) (hf : DifferentiableOn ℝ f (part a b W))
    (hp : p ∈ part a' b' W) : timeD a' b' f p = timeD a b f p :=
  ((timeD_has hW hf ⟨⟨h' hp.1.1,mem_univ _⟩,hp.2⟩).mono h').derivWithin
    (uniqueDiffOn_Icc h _ hp.1.1)

namespace NormalMetric

variable {a b a' b' Λ : ℝ} (N : NormalMetric a b Λ) (h : a' < b') (h' : Icc a' b' ⊆ Icc a b)
  {W : Set (Point 3)} {p : Point 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Point 3 → E}

/-- Restriction of the metric to a subinterval. -/
def sub : NormalMetric a' b' Λ where
  n := N.n
  g := N.g
  lt := h
  one_le := N.one_le
  smooth_n := N.smooth_n.mono (prod_mono h' subset_rfl)
  smooth_g := N.smooth_g.mono (prod_mono h' subset_rfl)
  lapse hp := N.lapse ⟨h' hp.1,mem_univ _⟩
  symm hp := N.symm ⟨h' hp.1,mem_univ _⟩
  bounds hp := N.bounds ⟨h' hp.1,mem_univ _⟩

theorem sub_wave (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u (part a b W)) (hp : p ∈ part a' b' W) :
    (N.sub h h').wave u p = N.wave u p := by
  have hs : part a' b' W ⊆ part a b W := fun q hq => ⟨⟨h' hq.1.1,mem_univ _⟩,hq.2⟩
  have h₁ : EqOn (fun q => (N.sub h h').μ q • timeD a' b' u q) (fun q => N.μ q • timeD a b u q)
      (part a' b' W) := fun q hq => by
    change N.μ q • timeD a' b' u q = _
    rw [timeD_restrict h h' hW (hu.differentiableOn (by simp)) hq]
  have h₂ : ContDiffOn ℝ ∞ (fun z => N.μ z • timeD a b u z) (part a b W) :=
    (N.smooth_μ.mono inter_subset_left).smul (smooth_timeD N.lt hW hu)
  unfold wave flow
  rw [timeD_congr hW hp h₁,timeD_restrict h h' hW (h₂.differentiableOn (by simp)) hp]
  rfl

end NormalMetric
end Curvature.Wave.Normal
