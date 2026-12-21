import Curvature.Initial.Annulus.Auxiliary.Result
import Curvature.Extension.Classical.Boundary.Weak.Source
import Curvature.Extension.Classical.Agreement.Congruence

/-!
# Support of the two constraint defects

Lemma 46.3(1),(2), `st:initial-defects:aux`. The two plateaus supply
equal germs on their interiors, hence equality of the differentiated
Christoffel symbols. Continuity includes the two boundary spheres.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic.Graph (Field Ambient)
open Extension.Classical (Choices Setup Matrix3 Spatial christoffel scalarCurvature normKsq)
open Extension.Radial (partial₁)

variable {c : Choices} {S : Setup c} {p : Parameters S} (D : CutoffInput p)

private theorem partial_congr {f f' : Ambient → ℝ} {x : Ambient}
    (h : f =ᶠ[𝓝 x] f') (i : Spatial) : partial₁ i f =ᶠ[𝓝 x] partial₁ i f' := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [partial₁,hy,partial₁]

theorem local_defects {g k g' k' : Field} {x : Ambient}
    (hg : g =ᶠ[𝓝 x] g') (hk : k =ᶠ[𝓝 x] k') :
    E g k x = E g' k' x ∧ J g k x = J g' k' x := by
  have hd (i j l : Spatial) :=
    partial_congr (hg.fun_comp (fun M : Matrix3 => M j l)) i
  have hΓ (i j l : Spatial) :
      christoffel partial₁ g i j l =ᶠ[𝓝 x] christoffel partial₁ g' i j l := by
    filter_upwards [hg,eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr (hd i j)] with y hy hf
    exact Extension.Classical.christoffel_congr_at (d := partial₁) (d' := partial₁) hy hf i j l
  have h₁ (i j l a : Spatial) := (partial_congr (hΓ j l a) i).eq_of_nhds
  have h₂ (i j l : Spatial) :
      partial₁ i (fun y => k y j l) x = partial₁ i (fun y => k' y j l) x :=
    (partial_congr (hk.fun_comp (fun M : Matrix3 => M j l)) i).eq_of_nhds
  have h₃ (i j l : Spatial) := (hΓ i j l).eq_of_nhds
  simp only [E,J,scalarCurvature,normKsq,Extension.Classical.divergence,h₁,h₂,h₃,
    hg.eq_of_nhds,hk.eq_of_nhds,and_self]

theorem smooth_defects : ContDiff ℝ ∞ (E D.g D.k) ∧ ContDiff ℝ ∞ (J D.g D.k) := by
  have hp : Extension.Classical.Positive D.g ⊤ := fun _ _ => D.positive _
  have hg := D.smooth_metric.contDiffOn (s := (univ : Set Ambient))
  have hk := D.smooth_second.contDiffOn (s := (univ : Set Ambient))
  exact ⟨contDiffOn_univ.mp ((Extension.Classical.Boundary.scalarCurvature_smooth (Ω := ⊤) hg hp).sub
    (Extension.Classical.Boundary.normKsq_smooth (Ω := ⊤) hg hk hp)),
    contDiffOn_univ.mp (Extension.Classical.Boundary.divergence_smooth (Ω := ⊤) hg hk hp)⟩

theorem vanish (x : Ambient) (hx : ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖) :
    E D.g D.k x = 0 ∧ J D.g D.k x = 0 := by
  let U := ball (0:Ambient) (3/4) ∪ (closedBall 0 1)ᶜ
  have he (y : Ambient) (hy : y ∈ U) : E D.g D.k y = 0 ∧ J D.g D.k y = 0 := by
    rcases hy with hy|hy
    · have h : ∀ᶠ z in 𝓝 y, D.g z = D.h z ∧ D.k z = D.l z :=
        (isOpen_ball.eventually_mem hy).mono fun _ hz => D.inner (mem_ball_zero_iff.mp hz).le
      obtain ⟨ha,hb⟩ := local_defects (g' := D.h) (k' := D.l) (h.mono fun _ hz => hz.1) (h.mono fun _ hz => hz.2)
      rw [ha,hb,E,J,D.h_eq,D.l_eq]
      exact ⟨sub_eq_zero.mpr (D.physical.constrained y).2.2,(D.physical.constrained y).2.1⟩
    · have h : ∀ᶠ z in 𝓝 y, D.g z = 1 ∧ D.k z = 0 :=
        (isClosed_closedBall.isOpen_compl.eventually_mem hy).mono fun _ hz =>
          D.outer (lt_of_not_ge (fun h => hz (mem_closedBall_zero_iff.mpr h))).le
      obtain ⟨ha,hb⟩ := local_defects (g' := fun _ => 1) (k' := fun _ => 0) (h.mono fun _ hz => hz.1) (h.mono fun _ hz => hz.2)
      rw [ha,hb]
      have hΓ (i j l : Spatial) : christoffel partial₁ (fun _ => 1) i j l = fun _ => 0 := by
        funext z
        simp [christoffel,partial₁]
      simp [E,J,scalarCurvature,normKsq,Extension.Classical.divergence,hΓ,partial₁]
      rfl
  have hm : x ∈ closure U := by
    unfold U
    rw [closure_union,closure_ball _ (by norm_num : (3:ℝ)/4 ≠ 0),
      closure_compl,interior_closedBall _ one_ne_zero]
    simpa [mem_ball,mem_closedBall] using hx
  have hE : EqOn (E D.g D.k) (fun _ => 0) U := fun _ hy => (he _ hy).1
  have hJ : EqOn (J D.g D.k) (fun _ => 0) U := fun _ hy => (he _ hy).2
  exact ⟨hE.closure (smooth_defects D).1.continuous continuous_const hm,
    hJ.closure (smooth_defects D).2.continuous continuous_const hm⟩

end Curvature.Initial.Annulus.Auxiliary
