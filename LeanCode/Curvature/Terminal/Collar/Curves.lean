import Curvature.Introduction.CauchyRestriction

/-!
# Causal curves in a union of two closed pieces

For `st:fd198-1:attach-collar`, step 3. A clock interval `K` is split at an interior value `u`.
If every curve which is inextendible in one of the two closed pieces reaches all levels of that
piece, then every curve which is inextendible in `K` reaches all levels of `K`. Such a curve
reaches `u`, since otherwise it stays in one piece, and its two parts at that parameter are
inextendible in the pieces. Causal curves are mapped by isometries defined near the curve.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Collar

open Causal (Curve Future Piece Pieces Restricted)

section Order

variable {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {γ : ℝ → Z}
    {D D' K A : Time.Domain} {u x₀ : ℝ}

/-- The lower end clause passes to a lower closed part and a smaller clock interval. -/
theorem lower_piece (hr : Restricted D K γ t) (hinc : StrictMonoOn (t ∘ γ) D.carrier)
    (hD : D'.carrier ⊆ D.carrier) (hl : ∀ x ∈ D.carrier, ∀ y ∈ D'.carrier, x ≤ y → x ∈ D'.carrier)
    (hA : A.carrier ⊆ K.carrier) (hi : ∀ x ∈ D'.carrier, t (γ x) ∈ A.carrier) :
    (∃ x, IsLeast D'.carrier x ∧ t (γ x) ∈ A.ends) ∨
      ¬ ∃ p : Z, t p ∈ A.carrier ∧ Tendsto (fun v : D' => γ v.val) atBot (𝓝 p) := by
  obtain ⟨a,ha,b,hb,hab⟩ := D'.proper
  rcases hr.lower with ⟨x,hx,he⟩|hn
  · have hxD : x ∈ D'.carrier := hl x hx.1 a ha (hx.2 (hD ha))
    refine .inl ⟨x,⟨hxD,fun y hy => hx.2 (hD hy)⟩,(A.ends_iff _).mpr ?_⟩
    rcases (K.ends_iff _).mp he with hm|hm
    · exact .inl ⟨hi x hxD,fun c hc => hm.2 (hA hc)⟩
    · have hlt : t (γ x) < t (γ b) :=
        hinc hx.1 (hD hb) ((hx.2 (hD ha)).trans_lt hab)
      exact absurd (hm.2 (hr.inside b (hD hb))) hlt.not_ge
  · refine .inr fun ⟨p,hp,hlim⟩ => hn ⟨p,hA hp,?_⟩
    let c : D → D' := fun v => ⟨min v.val a,
      hl _ (by rcases min_choice v.val a with h|h <;> rw [h]; exacts [v.property,hD ha])
        a ha (min_le_right _ _)⟩
    have hc : Tendsto c atBot atBot := by
      refine tendsto_atBot.mpr fun y => ?_
      filter_upwards [eventually_le_atBot (⟨y.val,hD y.property⟩ : D)] with v hv
      exact (min_le_left v.val a).trans hv
    refine (hlim.comp hc).congr' ?_
    filter_upwards [eventually_le_atBot (⟨a,hD ha⟩ : D)] with v hv
    exact congrArg γ (min_eq_left (show v.val ≤ a from hv))

/-- The upper end clause passes to an upper closed part and a smaller clock interval. -/
theorem upper_piece (hr : Restricted D K γ t) (hinc : StrictMonoOn (t ∘ γ) D.carrier)
    (hD : D'.carrier ⊆ D.carrier) (hl : ∀ x ∈ D.carrier, ∀ y ∈ D'.carrier, y ≤ x → x ∈ D'.carrier)
    (hA : A.carrier ⊆ K.carrier) (hi : ∀ x ∈ D'.carrier, t (γ x) ∈ A.carrier) :
    (∃ x, IsGreatest D'.carrier x ∧ t (γ x) ∈ A.ends) ∨
      ¬ ∃ p : Z, t p ∈ A.carrier ∧ Tendsto (fun v : D' => γ v.val) atTop (𝓝 p) := by
  obtain ⟨a,ha,b,hb,hab⟩ := D'.proper
  rcases hr.upper with ⟨x,hx,he⟩|hn
  · have hxD : x ∈ D'.carrier := hl x hx.1 b hb (hx.2 (hD hb))
    refine .inl ⟨x,⟨hxD,fun y hy => hx.2 (hD hy)⟩,(A.ends_iff _).mpr ?_⟩
    rcases (K.ends_iff _).mp he with hm|hm
    · have hlt : t (γ a) < t (γ x) :=
        hinc (hD ha) hx.1 (hab.trans_le (hx.2 (hD hb)))
      exact absurd (hm.2 (hr.inside a (hD ha))) hlt.not_ge
    · exact .inr ⟨hi x hxD,fun c hc => hm.2 (hA hc)⟩
  · refine .inr fun ⟨p,hp,hlim⟩ => hn ⟨p,hA hp,?_⟩
    let c : D → D' := fun v => ⟨max v.val b,
      hl _ (by rcases max_choice v.val b with h|h <;> rw [h]; exacts [v.property,hD hb])
        b hb (le_max_right _ _)⟩
    have hc : Tendsto c atTop atTop := by
      refine tendsto_atTop.mpr fun y => ?_
      filter_upwards [eventually_ge_atTop (⟨y.val,hD y.property⟩ : D)] with v hv
      exact (show y.val ≤ v.val from hv).trans (le_max_left v.val b)
    refine (hlim.comp hc).congr' ?_
    filter_upwards [eventually_ge_atTop (⟨b,hD hb⟩ : D)] with v hv
    exact congrArg γ (max_eq_left (show b ≤ v.val from hv))

/-- A parameter with an interior clock value is not the first one. -/
theorem exists_before (hr : Restricted D K γ t) (hx : x₀ ∈ D.carrier)
    (hu : t (γ x₀) ∉ K.ends) : ∃ y ∈ D.carrier, y < x₀ := by
  by_contra! hn
  rcases hr.lower with ⟨x,hx',he⟩|hl
  · exact hu ((le_antisymm (hx'.2 hx) (hn x hx'.1)) ▸ he)
  · refine hl ⟨γ x₀,hr.inside x₀ hx,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_le_atBot (⟨x₀,hx⟩ : D)] with v hv
    exact congrArg γ (le_antisymm (hn _ v.property) hv)

/-- A parameter with an interior clock value is not the last one. -/
theorem exists_after (hr : Restricted D K γ t) (hx : x₀ ∈ D.carrier)
    (hu : t (γ x₀) ∉ K.ends) : ∃ y ∈ D.carrier, x₀ < y := by
  by_contra! hn
  rcases hr.upper with ⟨x,hx',he⟩|hl
  · exact hu ((le_antisymm (hn x hx'.1) (hx'.2 hx)) ▸ he)
  · refine hl ⟨γ x₀,hr.inside x₀ hx,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (⟨x₀,hx⟩ : D)] with v hv
    exact congrArg γ (le_antisymm hv (hn _ v.property))

/-- The hitting property of the two closed pieces gives the one of the union. -/
theorem hits_of_pieces {A₁ A₂ : Time.Domain} (ht : Continuous t)
    (hA₁ : ∀ r, r ∈ A₁.carrier ↔ r ∈ K.carrier ∧ r ≤ u)
    (hA₂ : ∀ r, r ∈ A₂.carrier ↔ r ∈ K.carrier ∧ u ≤ r)
    (hu : u ∈ K.carrier) (hu' : u ∉ K.ends) (hc : ContinuousOn γ D.carrier)
    (hinc : StrictMonoOn (t ∘ γ) D.carrier) (hr : Restricted D K γ t)
    (h₁ : ∀ D' : Time.Domain, D'.carrier ⊆ D.carrier → Restricted D' A₁ γ t →
      ∀ r ∈ A₁.carrier, ∃ x ∈ D'.carrier, t (γ x) = r)
    (h₂ : ∀ D' : Time.Domain, D'.carrier ⊆ D.carrier → Restricted D' A₂ γ t →
      ∀ r ∈ A₂.carrier, ∃ x ∈ D'.carrier, t (γ x) = r) :
    ∀ r ∈ K.carrier, ∃ x ∈ D.carrier, t (γ x) = r := by
  have hs₁ : A₁.carrier ⊆ K.carrier := fun r h => ((hA₁ r).mp h).1
  have hs₂ : A₂.carrier ⊆ K.carrier := fun r h => ((hA₂ r).mp h).1
  have hu₁ : u ∈ A₁.carrier := (hA₁ u).mpr ⟨hu,le_rfl⟩
  have hu₂ : u ∈ A₂.carrier := (hA₂ u).mpr ⟨hu,le_rfl⟩
  have hmid : ∃ x ∈ D.carrier, t (γ x) = u := by
    by_contra! hm
    have hconn : IsPreconnected ((t ∘ γ) '' D.carrier) :=
      (isPreconnected_iff_ordConnected.mpr D.connected).image _ (ht.comp_continuousOn hc)
    have hcase : (∀ x ∈ D.carrier, t (γ x) < u) ∨ ∀ x ∈ D.carrier, u < t (γ x) := by
      by_contra! hn
      obtain ⟨⟨x,hx,hxu⟩,y,hy,hyu⟩ := hn
      obtain ⟨z,hz,he⟩ := hconn.ordConnected.out (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
        ⟨hyu,hxu⟩
      exact hm z hz he
    rcases hcase with h|h
    · have hi (x) (hx : x ∈ D.carrier) : t (γ x) ∈ A₁.carrier :=
        (hA₁ _).mpr ⟨hr.inside x hx,(h x hx).le⟩
      obtain ⟨x,hx,he⟩ := h₁ D Subset.rfl
        ⟨hi,lower_piece hr hinc Subset.rfl (fun x hx _ _ _ => hx) hs₁ hi,
          upper_piece hr hinc Subset.rfl (fun x hx _ _ _ => hx) hs₁ hi⟩ u hu₁
      exact hm x hx he
    · have hi (x) (hx : x ∈ D.carrier) : t (γ x) ∈ A₂.carrier :=
        (hA₂ _).mpr ⟨hr.inside x hx,(h x hx).le⟩
      obtain ⟨x,hx,he⟩ := h₂ D Subset.rfl
        ⟨hi,lower_piece hr hinc Subset.rfl (fun x hx _ _ _ => hx) hs₂ hi,
          upper_piece hr hinc Subset.rfl (fun x hx _ _ _ => hx) hs₂ hi⟩ u hu₂
      exact hm x hx he
  obtain ⟨x₀,hx₀,he₀⟩ := hmid
  intro r hrK
  rcases le_total r u with hru|hur
  · obtain ⟨y,hy,hlt⟩ := exists_before hr hx₀ (he₀ ▸ hu')
    let D₁ : Time.Domain := ⟨⟨D.carrier ∩ Iic x₀,D.connected.inter ordConnected_Iic⟩,
      y,⟨hy,hlt.le⟩,x₀,⟨hx₀,mem_Iic.mpr le_rfl⟩,hlt⟩
    have hi (x) (hx : x ∈ D₁.carrier) : t (γ x) ∈ A₁.carrier :=
      (hA₁ _).mpr ⟨hr.inside x hx.1,(hinc.monotoneOn hx.1 hx₀ hx.2).trans he₀.le⟩
    obtain ⟨x,hx,he⟩ := h₁ D₁ inter_subset_left
      ⟨hi,lower_piece hr hinc inter_subset_left
        (fun x hx y hy hxy => ⟨hx,hxy.trans hy.2⟩) hs₁ hi,
        .inl ⟨x₀,⟨⟨hx₀,mem_Iic.mpr le_rfl⟩,fun _ h => h.2⟩,he₀.symm ▸ (A₁.ends_iff u).mpr
          (.inr ⟨hu₁,fun c hc => ((hA₁ c).mp hc).2⟩)⟩⟩ r ((hA₁ r).mpr ⟨hrK,hru⟩)
    exact ⟨x,hx.1,he⟩
  · obtain ⟨y,hy,hlt⟩ := exists_after hr hx₀ (he₀ ▸ hu')
    let D₂ : Time.Domain := ⟨⟨D.carrier ∩ Ici x₀,D.connected.inter ordConnected_Ici⟩,
      x₀,⟨hx₀,mem_Ici.mpr le_rfl⟩,y,⟨hy,hlt.le⟩,hlt⟩
    have hi (x) (hx : x ∈ D₂.carrier) : t (γ x) ∈ A₂.carrier :=
      (hA₂ _).mpr ⟨hr.inside x hx.1,he₀.ge.trans (hinc.monotoneOn hx₀ hx.1 hx.2)⟩
    obtain ⟨x,hx,he⟩ := h₂ D₂ inter_subset_left
      ⟨hi,.inl ⟨x₀,⟨⟨hx₀,mem_Ici.mpr le_rfl⟩,fun _ h => h.2⟩,he₀.symm ▸ (A₂.ends_iff u).mpr
          (.inl ⟨hu₂,fun c hc => ((hA₂ c).mp hc).2⟩)⟩,
        upper_piece hr hinc inter_subset_left
          (fun x hx y hy hxy => ⟨hx,le_trans hy.2 hxy⟩) hs₂ hi⟩ r ((hA₂ r).mpr ⟨hrK,hur⟩)
    exact ⟨x,hx.1,he⟩

end Order

section Map

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField I' N}
    {T : ∀ p : M, TangentSpace I p} {T' : ∀ p : N, TangentSpace I' p}
    {i : N → M} {O : Set N} {γ : ℝ → N} {a b : ℝ} {D : Time.Domain}

/-- A piece of a causal curve is mapped by an isometry defined near the piece. -/
theorem piece_map (hc : Piece I' h T' γ a b) (hO : ∀ x ∈ Icc a b, γ x ∈ O)
    (hi : ∀ q ∈ O, ContMDiffAt I' I 1 i q)
    (hg : ∀ q ∈ O, ∀ u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q ∈ O, mfderiv I' I i q (T' q) = T (i q)) : Piece I g T (i ∘ γ) a b := by
  refine ⟨hc.lt,fun x hx => (hi _ (hO x hx)).comp_contMDiffWithinAt x (hc.smooth x hx),
    fun x hx => ?_⟩
  have hq := hO x hx
  have hd := (hc.smooth.mdifferentiableOn (by simp) _ hx).hasMFDerivWithinAt
  have he := ((hi _ hq).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [(he.comp_hasMFDerivWithinAt x hd).mfderivWithin
    ((uniqueDiffOn_Icc hc.lt).uniqueMDiffOn x hx)]
  have hf := hc.tangent x hx
  have hv := hf.directed
  rw [hg _ hq,hn _ hq] at hv
  refine ⟨fun h0 => ?_,(hg _ hq _ _).symm.trans_le hf.causal,hv⟩
  have hz : mfderiv I' I i (γ x) (mfderivWithin 𝓘(ℝ,ℝ) I' γ (Icc a b) x (1:ℝ)) = 0 := h0
  rw [hz,map_zero] at hv
  exact lt_irrefl _ hv

theorem pieces_map (hc : Pieces I' h T' γ a b) (hO : ∀ x ∈ Icc a b, γ x ∈ O)
    (hi : ∀ q ∈ O, ContMDiffAt I' I 1 i q)
    (hg : ∀ q ∈ O, ∀ u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q ∈ O, mfderiv I' I i q (T' q) = T (i q)) : Pieces I g T (i ∘ γ) a b := by
  induction hc with
  | single hc => exact .single (piece_map hc hO hi hg hn)
  | append h₁ h₂ i₁ i₂ =>
    exact .append (i₁ fun x hx => hO x ⟨hx.1,hx.2.trans h₂.lt.le⟩)
      (i₂ fun x hx => hO x ⟨h₁.lt.le.trans hx.1,hx.2⟩)

/-- A causal curve in an open set is mapped by an isometry of that set. -/
theorem curve_map (hc : Curve I' h T' D γ) (hO : ∀ x ∈ D.carrier, γ x ∈ O)
    (hi : ∀ q ∈ O, ContMDiffAt I' I 1 i q)
    (hg : ∀ q ∈ O, ∀ u v, h q u v = g (i q) (mfderiv I' I i q u) (mfderiv I' I i q v))
    (hn : ∀ q ∈ O, mfderiv I' I i q (T' q) = T (i q)) : Curve I g T D (i ∘ γ) :=
  ⟨fun x hx => (hi _ (hO x hx)).continuousAt.comp_continuousWithinAt (hc.continuous x hx),
    fun a ha b hb hab => pieces_map (hc.pieces a ha b hb hab)
      (fun x hx => hO x (D.connected.out ha hb hx)) hi hg hn⟩

/-- A curve on a part of its domain. -/
theorem curve_mono {D' : Time.Domain} (hc : Curve I' h T' D γ) (hD : D'.carrier ⊆ D.carrier) :
    Curve I' h T' D' γ :=
  ⟨hc.continuous.mono hD,fun a ha b hb hab => hc.pieces a (hD ha) b (hD hb) hab⟩

end Map

end Curvature.Terminal.Collar
