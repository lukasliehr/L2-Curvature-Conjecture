import Curvature.Introduction.CauchyRestriction.Hit

/-!
# Cauchy levels on an induced time cut

Lemma 134.9 (`st:finite-P1:cauchy-restriction`), causal part. Under
the cut inclusion the metric pulls back and the future normal pushes
forward. An ambient limit rules out inextendibility in the cut only
after its clock value has been shown to lie in the retained interval.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField I' N}
    {T : ∀ p : M, TangentSpace I p} {T' : ∀ p : N, TangentSpace I' p}
    {i : N → M} {γ : ℝ → N} {a b s : ℝ}
    {D J A : Time.Domain} {t : M → ℝ} {B : Set M} {B' : Set N}

theorem Future.map {q : N} {v : TangentSpace I' q} (hv : Future I' h T' q v)
    (hi : ∀ q u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q, mfderiv I' I i q (T' q) = T (i q)) :
    Future I g T (i q) (mfderiv I' I i q v) := by
  have hd := hv.directed
  rw [hi,hn] at hd
  refine ⟨fun he => ?_,(hi q v v).symm.trans_le hv.causal,hd⟩
  rw [he,map_zero] at hd
  exact lt_irrefl _ hd

theorem Piece.map (hc : Piece I' h T' γ a b) (hi : ContMDiff I' I 1 i)
    (hg : ∀ q u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q, mfderiv I' I i q (T' q) = T (i q)) :
    Piece I g T (i ∘ γ) a b := by
  refine ⟨hc.lt,hi.comp_contMDiffOn hc.smooth,fun x hx => ?_⟩
  have hd := (hc.smooth.mdifferentiableOn (by simp) _ hx).hasMFDerivWithinAt
  have he := ((hi (γ x)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [(he.comp_hasMFDerivWithinAt x hd).mfderivWithin ((uniqueDiffOn_Icc hc.lt).uniqueMDiffOn x hx)]
  exact (hc.tangent x hx).map hg hn

theorem Curve.map (hc : Curve I' h T' D γ) (hi : ContMDiff I' I 1 i)
    (hg : ∀ q u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q, mfderiv I' I i q (T' q) = T (i q)) :
    Curve I g T D (i ∘ γ) := by
  suffices hs : ∀ {a b}, Pieces I' h T' γ a b → Pieces I g T (i ∘ γ) a b from
    ⟨hi.continuous.comp_continuousOn hc.continuous,fun a ha b hb hab => hs (hc.pieces a ha b hb hab)⟩
  intro a b hγ
  induction hγ with
  | single h => exact .single (h.map hi hg hn)
  | append _ _ h₁ h₂ => exact .append h₁ h₂

omit [ChartedSpace H M] [ChartedSpace K N] in
theorem Inextendible.restricted (hc : Inextendible B' D γ)
    (he : Topology.IsEmbedding i) (hr : Set.range i = t ⁻¹' A.carrier)
    (hb : ∀ q ∈ B', t (i q) ∈ A.ends) : Restricted D A (i ∘ γ) t := by
  have hlim {f : Filter D} {p : M} (hp : t p ∈ A.carrier)
      (hl : Tendsto (fun u : D => (i ∘ γ) u.val) f (𝓝 p)) :
      ∃ q : N, Tendsto (fun u : D => γ u.val) f (𝓝 q) := by
    obtain ⟨q,rfl⟩ : p ∈ Set.range i := hr.symm ▸ (show p ∈ t ⁻¹' A.carrier from hp)
    exact ⟨q,he.tendsto_nhds_iff.mpr hl⟩
  constructor
  · intro x _
    change i (γ x) ∈ t ⁻¹' A.carrier
    rw [← hr]
    exact mem_range_self _
  · rcases hc.lower with ⟨x,hx,hb'⟩|hn
    · exact .inl ⟨x,hx,hb _ hb'⟩
    exact .inr fun ⟨_,hp,hl⟩ => hn (hlim hp hl)
  · rcases hc.upper with ⟨x,hx,hb'⟩|hn
    · exact .inl ⟨x,hx,hb _ hb'⟩
    exact .inr fun ⟨_,hp,hl⟩ => hn (hlim hp hl)

theorem Ambient.restrict (hM : Ambient I g T B t J) (ha : A.carrier ⊆ J.carrier)
    (he : Topology.IsEmbedding i) (hr : Set.range i = t ⁻¹' A.carrier)
    (hb : ∀ q ∈ B', t (i q) ∈ A.ends) (hi : ContMDiff I' I 1 i)
    (hg : ∀ q u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q, mfderiv I' I i q (T' q) = T (i q)) (hs : s ∈ A.carrier) :
    Cauchy I' h T' B' (t ∘ i) s := by
  apply Cauchy.of_future
  exact fun _ _ hc hin => hM.hit ha (hc.map hi hg hn) (hin.restricted he hr hb) hs

/-- The cut and ambient spaces may use different boundary models. The
ambient clock needs just one continuous derivative. -/
theorem cauchy_restriction [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (hg : SmoothMetric I g) (ht : ContMDiff I 𝓘(ℝ, ℝ) 1 t)
    (htime : ∀ p, clockSquare I g t p < 0)
    (hJ : ∀ p, t p ∈ J.carrier) (hboundary : ∀ p, t p ∈ J.ends → p ∈ B)
    (hcauchy : ∀ s ∈ J.carrier, Cauchy I g (normal I g t) B t s)
    (hline : ∀ p, ∃ l : ℝ → M, l (t p) = p ∧ (∀ s ∈ J.carrier, t (l s) = s) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 l J.carrier ∧
      ∀ s ∈ J.carrier, mfderivWithin 𝓘(ℝ, ℝ) I l J.carrier s (1:ℝ) =
        normalVelocity I g t (l s))
    (ha : A.carrier ⊆ J.carrier)
    (he : Topology.IsEmbedding i) (hr : Set.range i = t ⁻¹' A.carrier)
    (hb : ∀ q ∈ B', t (i q) ∈ A.ends) (hi : ContMDiff I' I 1 i)
    (hiso : ∀ q u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q, mfderiv I' I i q (normal I' h (t ∘ i) q) = normal I g t (i q))
    (hs : s ∈ A.carrier) :
    Cauchy I' h (normal I' h (t ∘ i)) B' (t ∘ i) s := by
  have hM : Ambient I g (normal I g t) B t J := by
    refine ⟨ht.continuous,hJ,hboundary,fun hc => hc.clock_strict hg ht htime,?_,hcauchy⟩
    intro p
    obtain ⟨l,he,hl,hr,hv⟩ := hline p
    exact ⟨l,he,hl,normal_curve htime hr hv⟩
  exact hM.restrict ha he hr hb hi hiso hn hs

end Curvature.Causal
