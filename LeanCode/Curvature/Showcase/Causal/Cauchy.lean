import Curvature.Showcase.Interface
import Curvature.Showcase.Global.Graph
import Curvature.Showcase.Causal.Pieces
import Curvature.WaveAtlas.CausalClock

/-!
# The Cauchy property from the limits of causal curves in the labels

Let every causal curve in the labels over an interval `(a,b)` with `0 ≤ a < b ≤ T`, in the sense of
the showcase, have limits at both ends. Then every level of the clock is a Cauchy hypersurface. An
inextendible future causal curve is parametrized by the clock (`Causal.Curve.causal_clock`). In the
labels it is a causal curve over the interior of its interval, so it has limits there, and these are
limits in the spacetime. By inextendibility both ends of the interval are attained on the boundary.
The boundary only has the times `0` and `T`, so the curve is defined on all of `[0,T]` and meets
every level exactly once. Only the `C¹` clock of a temporal spacetime is used.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe u v w z

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    {E : Type v} {H : Type w} {M : Type z} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M}

omit [IsManifold 𝓘₃ ∞ S] in
/-- A curve parametrized by the clock converges when its labels do, also at the ends. -/
theorem Curves.tendsto_of_label (P : Temporal.Parametrization I g J t F) {Q : Time.Domain}
    (hQ : Q.carrier ⊆ J.carrier) {c : ℝ → M} (hc : ∀ s ∈ Q.carrier, t (c s) = s)
    {l : Filter Q} {b : ℝ} (hb : b ∈ J.carrier) {q : S}
    (hu : Tendsto (fun u : Q => u.val) l (𝓝 b))
    (hx : Tendsto (fun u : Q => P.label (c u.val)) l (𝓝 q)) :
    Tendsto (fun u : Q => c u.val) l (𝓝 (F (b, q))) := by
  have hG : Tendsto (fun u : Q => ((⟨u.val, hQ u.property⟩ : J), P.label (c u.val))) l
      (𝓝 ((⟨b, hb⟩ : J), q)) := (tendsto_subtype_rng.mpr hu).prodMk_nhds hx
  refine ((P.embedding.continuous.tendsto ((⟨b, hb⟩ : J), q)).comp hG).congr fun u => ?_
  have he := Global.param_label P (c u.val)
  rwa [hc u.val u.property] at he

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)]
    {h : Temporal.Space I g J t} {P : Temporal.Parametrization I g J t F} {T : ℝ}
    {n : ℝ → S → ℝ} {γ : ℝ → Metric S} {κ : ℝ → Tensor2 S}
    (R : Represents h P T n γ κ)

include R

/-- A piece of a clock-parametrized causal curve at interior times is `C¹` in the labels, with speed
at most the lapse. -/
theorem Represents.piece_label {c : ℝ → M} {a b : ℝ}
    (hc : Causal.Piece I g (normal I g t) c a b) (hK : Icc a b ⊆ interior J.carrier)
    (ht : ∀ s ∈ Icc a b, t (c s) = s) :
    ContMDiffOn 𝓘(ℝ) 𝓘₃ 1 (P.label ∘ c) (Icc a b) ∧ ∀ s ∈ Icc a b,
      (γ s).inner ((P.label ∘ c) s) (mfderivWithin 𝓘(ℝ) 𝓘₃ (P.label ∘ c) (Icc a b) s (1 : ℝ))
        (mfderivWithin 𝓘(ℝ) 𝓘₃ (P.label ∘ c) (Icc a b) s (1 : ℝ)) ≤
          n s ((P.label ∘ c) s) ^ 2 := by
  have he : EqOn (fun s => F (s, (P.label ∘ c) s)) c (Icc a b) := by
    intro s hs
    have hp := Global.param_label P (c s)
    rwa [ht s hs] at hp
  obtain ⟨hx, hb⟩ := (Global.graph_piece_iff P h hc.lt hK).mp (hc.congr he)
  refine ⟨hx, fun s hs => ?_⟩
  have hs' : s ∈ Icc 0 T := R.carrier.le (interior_subset (hK hs))
  have hn := hb s hs
  rwa [R.metric s hs', R.lapse s hs'] at hn

/-- A clock-parametrized causal curve is a causal curve of the showcase in the labels. -/
theorem Represents.causalOn_label {Q : Time.Domain} {c : ℝ → M}
    (hc : Causal.Curve I g (normal I g t) Q c) (ht : ∀ s ∈ Q.carrier, t (c s) = s) {a b : ℝ}
    (hQ : Ioo a b ⊆ Q.carrier) (hJ : Ioo a b ⊆ interior J.carrier) :
    CausalOn n γ (P.label ∘ c) (Ioo a b) := by
  intro s hs
  obtain ⟨a', ha, ha'⟩ := exists_between hs.1
  obtain ⟨b', hb, hb'⟩ := exists_between hs.2
  obtain ⟨ε, hε, hl, hr, h₁, h₂⟩ := Curves.piece_sides
    (hc.pieces a' (hQ ⟨ha, ha'.trans hs.2⟩) b' (hQ ⟨hs.1.trans hb, hb'⟩) (ha'.trans hb))
    ⟨ha', hb⟩
  have hs₁ : Icc (s - ε) s ⊆ Ioo a b := fun r hr' =>
    ⟨by linarith [hr'.1], hr'.2.trans_lt hs.2⟩
  have hs₂ : Icc s (s + ε) ⊆ Ioo a b := fun r hr' =>
    ⟨hs.1.trans_le hr'.1, by linarith [hr'.2]⟩
  obtain ⟨hx₁, hb₁⟩ := R.piece_label h₁ (hs₁.trans hJ) fun r hr => ht r (hQ (hs₁ hr))
  obtain ⟨hx₂, -⟩ := R.piece_label h₂ (hs₂.trans hJ) fun r hr => ht r (hQ (hs₂ hr))
  refine ⟨⟨ε, hε, hx₁, hx₂⟩, fun (hd : MDifferentiableAt 𝓘(ℝ) 𝓘₃ (P.label ∘ c) s) => ?_⟩
  have hm : s ∈ Icc (s - ε) s := ⟨by linarith, le_rfl⟩
  have he : mfderivWithin 𝓘(ℝ) 𝓘₃ (P.label ∘ c) (Icc (s - ε) s) s =
      mfderiv 𝓘(ℝ) 𝓘₃ (P.label ∘ c) s :=
    mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc h₁.lt).uniqueMDiffOn s hm) hd
  have hn := hb₁ s hm
  rwa [he] at hn

section Limits

variable (hL : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x, CausalOn n γ x (Ioo a b) →
    (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p))

include hL

/-- If causal curves in the labels have limits at both ends, an inextendible clock-parametrized
causal curve is defined at all times. -/
theorem Represents.full_domain {Q : Time.Domain} {c : ℝ → M}
    (hc : Causal.Curve I g (normal I g t) Q c) (ht : ∀ s ∈ Q.carrier, t (c s) = s)
    (hi : Causal.Inextendible (I.boundary M) Q c) : Q.carrier = J.carrier := by
  have hsub : Q.carrier ⊆ J.carrier := fun s hs => ht s hs ▸ h.slab.values (c s)
  have hsub' : Q.carrier ⊆ Icc 0 T := hsub.trans R.carrier.le
  have lo : BddBelow Q.carrier := ⟨0, fun _ hs => (hsub' hs).1⟩
  have up : BddAbove Q.carrier := ⟨T, fun _ hs => (hsub' hs).2⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Q.proper
  have hne : Q.carrier.Nonempty := ⟨a₀, ha₀⟩
  obtain ⟨a, ha⟩ : ∃ a, a = sInf Q.carrier := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sSup Q.carrier := ⟨_, rfl⟩
  have hla : ∀ s ∈ Q.carrier, a ≤ s := fun s hs => ha ▸ csInf_le lo hs
  have hub : ∀ s ∈ Q.carrier, s ≤ b := fun s hs => hb ▸ le_csSup up hs
  have hab : a < b := (hla a₀ ha₀).trans_lt (hab₀.trans_le (hub b₀ hb₀))
  have haT : a ∈ Icc 0 T :=
    ⟨ha ▸ le_csInf hne fun _ hs => (hsub' hs).1, (hla a₀ ha₀).trans (hsub' ha₀).2⟩
  have hbT : b ∈ Icc 0 T :=
    ⟨(hsub' hb₀).1.trans (hub b₀ hb₀), hb ▸ csSup_le hne fun _ hs => (hsub' hs).2⟩
  have hIoo : Ioo a b ⊆ Q.carrier := by
    intro r hr
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne (ha ▸ hr.1)
    obtain ⟨z, hz, hrz⟩ := exists_lt_of_lt_csSup hne (hb ▸ hr.2)
    exact Q.connected.out hy hz ⟨hyr.le, hrz.le⟩
  obtain ⟨⟨p, hp⟩, q, hq⟩ := hL a haT b hbT hab _
    (R.causalOn_label hc ht hIoo (interior_maximal (hIoo.trans hsub) isOpen_Ioo))
  have hU : ∃ y, IsGreatest Q.carrier y ∧ c y ∈ I.boundary M := by
    by_cases hbQ : b ∈ Q.carrier
    · exact ⟨b, ⟨hbQ, hub⟩, hi.upper.attained ⟨hbQ, hub⟩⟩
    · refine hi.upper.resolve_right (not_not.mpr ⟨F (b, q), ?_⟩)
      have hm : map ((↑) : Q.carrier → ℝ) atTop = 𝓝[<] b :=
        map_coe_atTop_of_Ioo_subset (fun s hs => (hub s hs).lt_of_ne fun h' => hbQ (h' ▸ hs))
          fun _ _ => ⟨a, hab, hIoo⟩
      refine Curves.tendsto_of_label P hsub ht (R.carrier.ge hbT)
        (hm.le.trans nhdsWithin_le_nhds) ?_
      rw [← hm] at hq
      exact tendsto_map'_iff.mp hq
  have hD : ∃ y, IsLeast Q.carrier y ∧ c y ∈ I.boundary M := by
    by_cases haQ : a ∈ Q.carrier
    · exact ⟨a, ⟨haQ, hla⟩, hi.lower.attained ⟨haQ, hla⟩⟩
    · refine hi.lower.resolve_right (not_not.mpr ⟨F (a, p), ?_⟩)
      have hm : map ((↑) : Q.carrier → ℝ) atBot = 𝓝[>] a :=
        map_coe_atBot_of_Ioo_subset
          (fun s hs => (hla s hs).lt_of_ne fun h' => haQ (h' ▸ hs)) fun _ _ => ⟨b, hab, hIoo⟩
      refine Curves.tendsto_of_label P hsub ht (R.carrier.ge haT)
        (hm.le.trans nhdsWithin_le_nhds) ?_
      rw [← hm] at hp
      exact tendsto_map'_iff.mp hp
  obtain ⟨y, hy, hyb⟩ := hU
  obtain ⟨z, hz, hzb⟩ := hD
  have hzy : z < y := (hz.2 ha₀).trans_lt (hab₀.trans_le (hy.2 hb₀))
  have hye : y ∈ J.ends := ht y hy.1 ▸ (h.boundary (c y)).mp hyb
  have hze : z ∈ J.ends := ht z hz.1 ▸ (h.boundary (c z)).mp hzb
  have hy' : IsGreatest J.carrier y := ((J.ends_iff y).mp hye).resolve_left fun hl =>
    absurd (hl.2 (hsub hz.1)) (not_le.mpr hzy)
  have hz' : IsLeast J.carrier z := ((J.ends_iff z).mp hze).resolve_right fun hg =>
    absurd (hg.2 (hsub hy.1)) (not_le.mpr hzy)
  exact hsub.antisymm fun r hr => Q.connected.out hz.1 hy.1 ⟨hz'.2 hr, hy'.2 hr⟩

/-- If every causal curve in the labels over an interval in `[0,T]` has limits at both ends, every
level of the clock is a Cauchy hypersurface. -/
theorem Represents.cauchy_of_limits :
    ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s := by
  intro s hs
  refine Causal.Cauchy.of_future fun D c₀ hc₀ hi₀ => ?_
  obtain ⟨Q, e, c, -, -, hec, hc, ht, -, -, hi⟩ :=
    hc₀.causal_clock h.slab.metric.toSmoothMetric h.slab.clock h.slab.timelike
  have hQ : Q.carrier = J.carrier :=
    R.full_domain hL hc ht ((hi (I.boundary M)).mpr hi₀)
  refine ⟨e.symm ⟨s, hQ.ge hs⟩, ?_, fun y hy => ?_⟩
  · exact (hec _).1.symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  · refine e.injective (Subtype.ext ?_)
    rw [e.apply_symm_apply]
    exact (hec y).1.trans hy

end Limits

end Curvature.Showcase
