import Curvature.Registration.Prefix.Commute.Calculus
import Curvature.Geometry.MetricDefinitions.NormalFrame
import Curvature.Cartan.Ricci

/-!
# Differentiating curvature components in a frame parallel at a point

In `jet:commute` the starting basis is arbitrary. A local isometry of
the central fibre supplies one smooth frame with constant Gram matrix,
and vanishing covariant derivative at the centre. Equality on the
extended chart target suffices, even at a face.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Prefix.Commute

open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {O : Set M}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)


def input {V : Type*} (e : Slot → V) (l : Word) (n : ℕ) (j : Fin n) :=
  e (l.getD j.val 0)

def entries (e : Basis Slot ℝ (TangentSpace I p)) : Jet := fun l =>
  hg.jet (l.length-4) p (input e l _)

theorem entries_eq (e : Basis Slot ℝ (TangentSpace I p)) {l : Word} {n : ℕ}
    (h : l.length - 4 = n) :
    entries hg e l = hg.jet n p (input e l _) := by
  unfold entries
  rw [h]

theorem entries_ofFn (e : Basis Slot ℝ (TangentSpace I p)) {n : ℕ}
    (J : Fin (4+n) → Slot) :
    entries hg e (List.ofFn J) = hg.jet n p (fun i => e (J i)) := by
  rw [entries_eq hg e (show (List.ofFn J).length - 4 = n by rw [List.length_ofFn]; omega)]
  apply congrArg
  funext i
  simp [input]

def inverse (g : BilinearField I M) {p : M} (e : Basis Slot ℝ (TangentSpace I p)) : Metric :=
  (Cartan.gram g e)⁻¹

def chartEntries (G : E → Form E) (P : E → Lin E E) (b : Slot → E) (y : E) : Jet :=
  fun l => curvatureJet G (l.length-4) y (fun i => P y (input b l _ i))

private theorem chart_prepend {G : E → Form E} {P : E → Lin E E} {V : Set E} {x : E}
    (hG : IsMetricOn G V) (hx : x ∈ V) (hP : DifferentiableAt ℝ P x)
    (h₀ : P x = ContinuousLinearMap.id ℝ E)
    (hn : ∀ u v, fderiv ℝ (fun y => P y v) x u + christoffel G x u (P x v) = 0)
    (b : Slot → E) (a : Slot) (l : Word) (hl : 4 ≤ l.length) :
    Slope x (b a) (fun y => chartEntries G P b y l) (chartEntries G P b x (a::l)) := by
  letI := FiniteDimensional.complete ℝ E
  let n := l.length-4
  let w := input b l (4+n)
  have hc := ((hG.smooth_curvatureJet n).contDiffAt (hG.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have hd (i : Fin (4+n)) : DifferentiableAt ℝ (fun y => P y (w i)) x :=
    hP.clm_apply (differentiableAt_const _)
  have H := hc.hasFDerivAt.continuousMultilinearMap_apply (g := fun i y => P y (w i))
    (fun i => (hd i).hasFDerivAt)
  refine ⟨H.differentiableAt,?_⟩
  have he : chartEntries G P b x (a::l) =
      covDeriv (christoffel G) (curvatureJet G n) x (Fin.cons (b a) w) := by
    unfold chartEntries
    rw [show (a::l).length-4 = n+1 by simp only [List.length_cons]; unfold n; omega]
    change covDeriv _ _ x _ = _
    apply congrArg
    funext j
    rw [h₀,ContinuousLinearMap.id_apply]
    cases j using Fin.cases <;> rfl
  change fderiv ℝ (fun y => curvatureJet G n y (fun i => P y (w i))) x (b a) = _
  rw [he,H.fderiv,covDeriv_apply]
  have hw (i) := eq_neg_of_add_eq_zero_left (hn (b a) (w i))
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,hw,h₀,ContinuousLinearMap.id_apply,Fin.cons_zero,
    Fin.cons_succ,Fin.tail_cons,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (curvatureJet G n x).toMultilinearMap.map_update_neg w i _

include ha in
theorem motion (ho : IsOpen O) (hp : p ∈ O) (e : Basis Slot ℝ (TangentSpace I p)) :
    ∃ (x : E) (s : Set E) (v : Slot → E) (X : E → Jet),
      x ∈ s ∧ UniqueDiffWithinAt ℝ s x ∧ X x = entries hg e ∧
      (∀ a, JetSlope x (v a) X (pre [a] (entries hg e))) ∧
      ∀ᶠ y in 𝓝[s] x, ∃ q ∈ O, ∃ c : Basis Slot ℝ (TangentSpace I q),
        X y = entries hg c ∧ inverse g c = inverse g e := by
  let φ := extChartAt I p
  let x := φ p
  let G := hg.representative p
  obtain ⟨U,hU⟩ := hg.representative_spec p
  obtain ⟨W,P,hw,hx,hs,hP,h₀,hi,hn⟩ := hU.metric.local_normalizer hU.mem
  let b := fun i => chartD I p p (e i)
  let X := chartEntries G P b
  have he : X x = entries hg e := by
    funext l
    have hpx : P x = ContinuousLinearMap.id ℝ E := h₀
    simp only [X,chartEntries,hpx,ContinuousLinearMap.id_apply]
    exact (hg.jet_on ha hU (l.length-4) hU.source hU.mem (input e l _)).symm
  have hx' : x ∈ φ.target := mem_extChartAt_target p
  refine ⟨x,φ.target,b,X,hx',uniqueDiffWithinAt_extChartAt_target p,he,?_,?_⟩
  · intro a l hl
    have hh := chart_prepend hU.metric hU.mem
      ((hP.contDiffAt (hw.mem_nhds hx)).differentiableAt (by simp)) h₀ hn b a l hl
    rw [← he]
    exact hh
  have hc : Tendsto φ.symm (𝓝[φ.target] x) (𝓝 p) := by
    have hh := (continuousOn_extChartAt_symm p) x hx'
    change Tendsto φ.symm (𝓝[φ.target] x) (𝓝 (φ.symm (φ p))) at hh
    rwa [φ.left_inv hU.source] at hh
  filter_upwards [self_mem_nhdsWithin,hc.eventually (ho.eventually_mem hp),
    mem_nhdsWithin_of_mem_nhds (hw.mem_nhds hx)] with y hy hq hy'
  obtain ⟨q,hq',rfl⟩ := φ.surjOn hy
  rw [φ.left_inv hq'] at hq
  have hinj : Function.Injective (P (φ q)) := by
    intro u v huv
    apply (hU.metric.invertible _ hU.mem).injective
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← hi _ hy',← hi _ hy',huv]
  obtain ⟨A,hA⟩ := chartD_invertible I hU.source
  obtain ⟨B,hB⟩ := chartD_invertible I hq'
  let L := LinearEquiv.ofInjectiveEndo (P (φ q)).toLinearMap hinj
  let c := ((e.map A.toLinearEquiv).map L).map B.symm.toLinearEquiv
  have hd (i) : chartD I p q (c i) = P (φ q) (b i) := by
    rw [← hB]
    change B (B.symm (P (φ q) (A (e i)))) = _
    rw [B.apply_symm_apply]
    exact congrArg (P (φ q)) (DFunLike.congr_fun hA _)
  refine ⟨q,hq,c,?_,?_⟩
  · funext l
    rw [entries,hg.jet_on ha hU _ hq' (hs hy')]
    simp only [input,hd]
    rfl
  · unfold inverse
    congr 1
    ext i j
    rw [Cartan.gram,Cartan.gram,Matrix.of_apply,Matrix.of_apply,
      ← hU.eval hq' (hs hy'),hd,hd,hi _ hy']
    exact hU.eval hU.source hU.mem _ _

end Curvature.Registration.Prefix.Commute
