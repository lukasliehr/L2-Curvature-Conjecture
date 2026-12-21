import Curvature.Graph.JetBound.Time

/-!
# Jets of a trajectory and a driven linear equation

A uniform bound on the positive derivatives of a path is enough
to compose the metric jets with that path. The path itself may
leave every bounded set. The spatial derivative of the flow
satisfies a second, triangular equation.
-/

open Filter Set Finset
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph
variable {ι E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]


namespace JetBound
variable {n : ℕ} {x : ι → E} {w : ι → ℝ} {a : ι → ℝ → F} {f : ι → F → G}
    {l : StrongDual ℝ E}

theorem point (hu : JetBound n x w (fun i => a i ∘ l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖a i (l (x i))‖ ≤ C * w i := by
  obtain ⟨C,hc,h⟩ := hu.estimate 0 (Nat.zero_le _)
  exact ⟨C,hc,fun i => by simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using h i⟩

theorem velocity {V : G → F}
    (hu : ∀ i, ContDiffAt ℝ ∞ (a i ∘ l) (x i))
    (hf : JetBound n (fun i => (a i ∘ l) (x i)) (fun _ => 1) f)
    (hv : JetBound n (fun i => (f i ∘ (a i ∘ l)) (x i)) (fun _ => 1) (fun _ => V))
    (he : ∀ i, ∀ᶠ z in 𝓝 (x i), HasDerivAt (a i) (V (f i (a i (l z)))) (l z)) :
    JetBound n x (fun _ => 1) (fun i => fderiv ℝ (a i ∘ l)) := by
  induction n with
  | zero =>
    apply time (v := fun i z => V (f i (a i (l z)))) l _ he
    obtain ⟨C,hc,h⟩ := hv.estimate 0 le_rfl
    refine of_zero (fun i => (hv.smooth i).comp (x i) ((hf.smooth i).comp (x i) (hu i)))
      (fun _ => zero_le_one) hc ?_
    exact fun i => by simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using h i
  | succ n ih =>
    have hd := ih (hf.lower (Nat.le_succ n)) (hv.lower (Nat.le_succ n))
    have hg := hf.comp_succ (u := fun i => a i ∘ l) hu hd
    exact time l (hv.comp (x := x) (u := fun i => f i ∘ (a i ∘ l)) hg) he

theorem along (hu : ∀ i, ContDiffAt ℝ ∞ (a i ∘ l) (x i))
    (hf : JetBound n (fun i => (a i ∘ l) (x i)) w f)
    (hv : JetBound n x (fun _ => 1) (fun i => fderiv ℝ (a i ∘ l))) :
    JetBound n x w (fun i => f i ∘ (a i ∘ l)) := by
  cases n with
  | zero =>
    obtain ⟨C,hc,h⟩ := hf.estimate 0 le_rfl
    refine of_zero (fun i => (hf.smooth i).comp (x i) (hu i)) hf.nonneg hc ?_
    exact fun i => by simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using h i
  | succ n => exact hf.comp_succ (x := x) (u := fun i => a i ∘ l) hu (hv.lower (Nat.le_succ _))

theorem driven {u : ι → E → G} {z : ι → E → H} {A : G × F → H →L[ℝ] F}
    (hu : JetBound n x (fun _ => 1) u)
    (hz : JetBound n x (fun _ => 1) z)
    (ha : JetBound 0 x (fun _ => 1) (fun i => a i ∘ l))
    (hA : JetBound n (fun i => (u i (x i),a i (l (x i)))) (fun _ => 1) (fun _ => A))
    (he : ∀ i, ∀ᶠ p in 𝓝 (x i), HasDerivAt (a i) (A (u i p,a i (l p)) (z i p)) (l p)) :
    JetBound n x (fun _ => 1) (fun i => a i ∘ l) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have hb := ih (hu.lower (Nat.le_succ n)) (hz.lower (Nat.le_succ n))
      (hA.lower (Nat.le_succ n))
    have h := (hu.lower (Nat.le_succ n)).prod hb
    exact time_succ l ha (((hA.lower (Nat.le_succ n)).comp (x := x)
      (u := fun i y => (u i y,(a i ∘ l) y)) h).act
      (hz.lower (Nat.le_succ n))) he

theorem linear {g : ι → E →L[ℝ] F} {D C : ℝ} (_hd : 0 ≤ D) (hc : 0 ≤ C)
    (hb : ∀ i, ‖g i‖ ≤ C) (hx : ∀ i, ‖g i (x i)‖ ≤ D) (n : ℕ) :
    JetBound n x (fun _ => 1) (fun i => g i) := by
  refine ⟨fun i => (g i).contDiff.contDiffAt,fun _ => zero_le_one,fun k _ => ?_⟩
  refine ⟨max C D,le_max_of_le_left hc,fun i => ?_⟩
  rw [mul_one]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (hx i).trans (le_max_right _ _)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,show fderiv ℝ (g i) = fun _ => g i by
      funext y; exact (g i).hasFDerivAt.fderiv]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero]
      exact (hb i).trans (le_max_left _ _)
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      simp only [Pi.zero_apply,norm_zero]
      exact le_max_of_le_left hc

end JetBound
end Curvature.Graph
