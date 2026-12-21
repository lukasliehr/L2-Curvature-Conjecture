import Curvature.Initial.InverseJets.Words
import Curvature.Initial.Continuity.Transport.Algebra

/-!
# Mixed derivatives of the inverse remainder

Lemma 45.11 (`st:fd057-1:inverse-jets`). The order-dependent
constant is chosen before the open chart, the coordinate map,
the graph and the point. In the project convention the argument
of the height is (λ, z+R, y). The proof only needs smoothness
of the rotation field and the stated bounds on its evaluated
coordinate map.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Initial.InverseJets
open Parabolic.Graph (Plane Ambient horizontal vertical)
open Sobolev (MultiIndex)
open RicciCoordinates (Mat)

def coordinates (Q : Plane → Mat 3) (p : Source) := euclideanOperator (Q p.2)ᵀ p.1

theorem coordinates_smooth {Λ : Set Plane} {Q : Plane → Mat 3} (hQ : ContDiffOn ℝ ∞ Q Λ) :
    ContDiffOn ℝ ∞ (coordinates Q) (univ ×ˢ Λ) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  simp only [coordinates,Continuity.Transport.transpose_apply]
  have hc : ContDiffOn ℝ ∞ (fun w : Source => Q w.2) (univ ×ˢ Λ) :=
    hQ.comp contDiffOn_snd fun _ hw => hw.2
  exact ContDiffOn.sum fun j _ =>
    ((RicciCoordinates.coord j i).contDiff.comp_contDiffOn hc).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn contDiffOn_fst)

theorem timeSlope_eq {r : Target → ℝ} {p : Target} (hr : ContDiffAt ℝ ∞ r p) :
    timeSlope r p = deriv (fun s => r (p.1,s,p.2.2)) p.2.1 := by
  have hd := (hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id' p.2.1).prodMk
    (hasDerivAt_const p.2.1 p.2.2))
  exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2.1 hd).deriv.symm

theorem estimate (j : ℕ) {M L c : ℝ} (hM : 0 < M) (hL : 0 < L) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Set Plane} {Q : Plane → Mat 3}
      {Ω : Set Source} {V : Set Target} {R : Source → ℝ} {r : Target → ℝ}
      {ε : ℝ} {x : Source},
      IsOpen Λ → ContDiffOn ℝ ∞ Q Λ → x.2 ∈ Λ →
      IsOpen Ω → x ∈ Ω → ContDiffOn ℝ ∞ R Ω →
      IsOpen V → ContDiffOn ℝ ∞ r V → arguments (coordinates Q) R x ∈ V →
      (∀ y ∈ Ω, R y = -r (arguments (coordinates Q) R y)) →
      ε ∈ Ioc (0:ℝ) 1 →
      c ≤ 1 + timeSlope r (arguments (coordinates Q) R x) →
      (∀ i ≤ j+2, Restricted (iteratedFDeriv ℝ i r (arguments (coordinates Q) R x)) (M*ε)) →
      (∀ i : ℕ, 0 < i → i ≤ j+2 → ∀ w : Fin i → Letter, ‖jet (coordinates Q) x w‖ ≤ L) →
      ∀ {β : MultiIndex 3} {α : MultiIndex 2}, (∑ i, β i) ≤ j → (∑ i, α i) ≤ 2 →
        |Mixed.derivs xAxis β (Mixed.derivs parameterAxis α R) x| ≤ C * ε := by
  refine ⟨constant M L c (j+2),constant_pos hM _ _ _,?_⟩
  intro Λ Q Ω V R r ε x hΛ hQ hl ho hx hR hv hr hy he hε hs hout hin β α hb ha
  have hd : Data (j+2) M L c ε x (coordinates Q) R r :=
    ⟨hM,hL,hc,hε,(coordinates_smooth hQ).contDiffAt ((isOpen_univ.prod hΛ).mem_nhds
        ⟨mem_univ _,hl⟩),hR.contDiffAt (ho.mem_nhds hx),hr.contDiffAt (hv.mem_nhds hy),
      (ho.eventually_mem hx).mono he,hs,hout,hin⟩
  exact hd.mixed ho hR hx hb ha

end Curvature.Initial.InverseJets
