import Curvature.Registration.WaveHit.Germ

/-!
# Composition of comparisons on open subsets

For `st:fd217-1:wave-hit`, compare on the closed cuts first and compose
with their inclusions only below the new upper face. All differential
identities are ambient identities, including at the initial face.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Registration.WaveHit

variable {E E' E'' H H' H'' M M' P N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace P] [ChartedSpace H'' P]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''}
    {g : BilinearField I M} {g' : BilinearField J M'} {g'' : BilinearField K P}
    {t : M → ℝ} {t' : M' → ℝ} {t'' : P → ℝ}
    {ι : N → M} {ι' : N → M'} {ι'' : N → P} {b : ℝ}
    {e : OpenPartialHomeomorph M M'} {u : OpenPartialHomeomorph M' P}

theorem right_deriv {q : M'} (hq : q ∈ e.target)
    (he : MDifferentiableAt I J e (e.symm q)) (hi : MDifferentiableAt J I e.symm q)
    (v : TangentSpace J q) :
    mfderiv I J e (e.symm q) (mfderiv J I e.symm q v) = v := by
  have ha : e ∘ e.symm =ᶠ[𝓝 q] id :=
    (e.open_target.eventually_mem hq).mono fun _ hz => e.right_inv hz
  have hd := mfderiv_comp_apply q he hi v
  rw [ha.mfderiv_eq (I := J) (I' := J),mfderiv_id] at hd
  exact hd.symm

theorem Match.symm (he : Match I J g g' t t' ι ι' b e) :
    Match J I g' g t' t ι' ι b e.symm := by
  refine ⟨he.target,he.source,he.inverse,he.isometry,?_,he.invLabels,he.invNormal,
    he.labels,he.normal⟩
  intro q hq v
  have hh := he.future _ (e.map_target hq) (mfderiv J I e.symm q v)
  have hd := right_deriv hq (he.isometry.differentiable (e.map_target hq))
    (he.inverse.differentiable hq) v
  rw [hd,e.right_inv hq] at hh
  exact hh.symm

private theorem isometry_trans (he : IsometryOn I J g g' e.source e)
    (hu : IsometryOn J K g' g'' u.source u) :
    IsometryOn I K g g'' (e.trans u).source (e.trans u) := by
  have h (p) (hp : p ∈ (e.trans u).source) : Germ I K (u ∘ e) p :=
    Germ.comp (f := e) (Y := u)
      ⟨(hu.smooth.contMDiffAt (hu.openSet.mem_nhds hp.2)).continuousAt,hu.extensions _ hp.2⟩
      ⟨(he.smooth.contMDiffAt (he.openSet.mem_nhds hp.1)).continuousAt,he.extensions _ hp.1⟩
  refine ⟨(e.trans u).open_source,fun p hp => (h p hp).smooth.contMDiffWithinAt,
    fun p hp => (h p hp).ext,fun p hp v w => ?_⟩
  have hu' : e p ∈ u.source := hp.2
  rw [he.metric _ hp.1,hu.metric _ hu',← mfderiv_comp_apply p (hu.differentiable hu')
    (he.differentiable hp.1),← mfderiv_comp_apply p (hu.differentiable hu')
    (he.differentiable hp.1)]
  rfl

private theorem cap_trans (he : Match I J g g' t t' ι ι' b e)
    (hu : Match J K g' g'' t' t'' ι' ι'' b u) (x : N) (hx : ι x ∈ (e.trans u).source) :
    (e.trans u) (ι x) = ι'' x ∧ mfderiv I K (e.trans u) (ι x) (normal I g t (ι x)) =
      normal K g'' t'' (ι'' x) := by
  have hl := he.labels _ hx.1
  have hm : ι' x ∈ u.source := hl ▸ (show e (ι x) ∈ u.source from hx.2)
  refine ⟨(congrArg u hl).trans (hu.labels x hm),?_⟩
  change mfderiv I K (u ∘ e) (ι x) _ = _
  have hu' : e (ι x) ∈ u.source := hx.2
  rw [mfderiv_comp_apply _ (hu.isometry.differentiable hu') (he.isometry.differentiable hx.1),
    he.normal _ hx.1,hl,hu.normal _ hm]

theorem Match.trans (he : Match I J g g' t t' ι ι' b e)
    (hu : Match J K g' g'' t' t'' ι' ι'' b u) :
    Match I K g g'' t t'' ι ι'' b (e.trans u) := by
  refine ⟨fun p hp => he.source p hp.1,fun p hp => hu.target p hp.1,
    isometry_trans he.isometry hu.isometry,
    isometry_trans (e := u.symm) (u := e.symm) hu.inverse he.inverse,?_,
    fun _ hx => (cap_trans he hu _ hx).1,fun _ hx => (cap_trans he hu _ hx).2,
    fun _ hx => (cap_trans hu.symm he.symm _ hx).1,fun _ hx => (cap_trans hu.symm he.symm _ hx).2⟩
  intro p hp v
  have hu' : e p ∈ u.source := hp.2
  have hh := (he.future p hp.1 v).trans (hu.future _ hu' _)
  rw [← mfderiv_comp_apply _ (hu.isometry.differentiable hu') (he.isometry.differentiable hp.1)] at hh
  exact hh

end Curvature.Registration.WaveHit
