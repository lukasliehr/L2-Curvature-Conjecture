import Curvature.Registration.WaveHit.Overlap

/-!
# The wave comparison is a smooth isometry on both sides

In `st:fd217-1:wave-hit`, the identity in the common chart gives the
metric and orientation identities at every point. The initial label
and normal identities follow from the common chart on the cap.
-/

open Filter MeasureTheory Module Set IsManifold Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit.Patch

open Harmonic (X)
open Scalar (Target)
open Einstein (point spacePart)
open Sobolev (axis)

local notation "A" => 𝓘(ℝ,Target)

variable {E E' H H' M M' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {g : BilinearField I M} {g' : BilinearField I' M'} {t : M → ℝ} {t' : M' → ℝ}
    {ι : N → M} {ι' : N → M'} {F : ℝ × N → M} {F' : ℝ × N → M'}
    {a b s : ℝ} {x : N} {G : Target → Chart.Form Target} {χ : OpenPartialHomeomorph N X}
    (P : Patch I g t ι F G χ b) (Q : Patch I' g' t' ι' F' G χ b)

variable [IsManifold I' ∞ M'] [FiniteDimensional ℝ E']
    {p : M}

theorem send_germ (hp : p ∈ P.overlap Q) : Germ I I' (P.send Q) p := by
  have hm := (P.send_spec Q hp).1.1
  refine Germ.lift ((P.send_continuous Q).continuousAt ((P.overlap_open Q).mem_nhds hp))
    (.of_smooth Q.smooth Q.extensions _) (Q.inv _ hm)
    (.of_smooth P.smooth P.extensions _) ?_
  exact ((P.overlap_open Q).eventually_mem hp).mono fun _ hz => (P.send_spec Q hz).2

theorem send_deriv (hp : p ∈ P.overlap Q) (v : TangentSpace I p) :
    mvfderiv I' Q.Y (P.send Q p) (mfderiv I I' (P.send Q) p v) = mvfderiv I P.Y p v := by
  have he : Q.Y ∘ P.send Q =ᶠ[𝓝 p] P.Y :=
    ((P.overlap_open Q).eventually_mem hp).mono fun _ hz => (P.send_spec Q hz).2
  have hd := mfderiv_comp_apply p (Q.smooth.mdifferentiable (by simp) _)
    (P.send_germ Q hp).diff v
  rw [he.mfderiv_eq (I := I) (I' := A)] at hd
  exact hd.symm

theorem send_isometry : IsometryOn I I' g g' (P.overlap Q) (P.send Q) := by
  refine ⟨P.overlap_open Q,fun p hp => (P.send_germ Q hp).smooth.contMDiffWithinAt,
    fun p hp => (P.send_germ Q hp).ext,fun p hp v w => ?_⟩
  obtain ⟨hm,he⟩ := P.send_spec Q hp
  rw [P.metric p hp.1,Q.metric _ hm.1,P.send_deriv Q hp,P.send_deriv Q hp,he]

theorem send_initial (hx : ι x ∈ P.overlap Q) :
    P.send Q (ι x) = ι' x ∧ mfderiv I I' (P.send Q) (ι x) (normal I g t (ι x)) =
      normal I' g' t' (ι' x) := by
  obtain ⟨hQ,he⟩ := P.send_spec Q hx
  have hq := (Q.face x).mpr ((P.face x).mp hx.1)
  have he' := Q.inj hQ.1 hq
    (he.trans ((P.initial x hx.1).2.1.trans (Q.initial x hq).2.1.symm))
  refine ⟨he',?_⟩
  have hd := P.send_deriv Q hx (normal I g t (ι x))
  rw [he'] at hd
  exact (Q.inv _ hq).injective (hd.trans
    ((P.initial x hx.1).2.2.trans (Q.initial x hq).2.2.symm))

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

theorem transition_match :
    Match I I' g g' t t' ι ι' b (P.transition Q) := by
  refine ⟨fun _ hp => hp.2.1,fun _ hq => hq.2.1,P.send_isometry Q,Q.send_isometry P,
    ?_,fun _ hx => (P.send_initial Q hx).1,fun _ hx => (P.send_initial Q hx).2,
    fun _ hx => (Q.send_initial P hx).1,fun _ hx => (Q.send_initial P hx).2⟩
  intro p hp v
  change p ∈ P.overlap Q at hp
  obtain ⟨hm,he⟩ := P.send_spec Q hp
  change _ ↔ Timelike g' (mfderiv I I' (P.send Q) p v) ∧
    0 < mvfderiv I' t' (P.send Q p) (mfderiv I I' (P.send Q) p v)
  rw [P.future p hp.1,Q.future _ hm.1,P.send_deriv Q hp,he]

end Curvature.Registration.WaveHit.Patch
