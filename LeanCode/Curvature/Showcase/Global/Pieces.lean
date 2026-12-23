import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Showcase.Global.Graph

/-!
# From local bounds to finite causal subdivisions

The square of the velocity of a `C¹` curve is continuous up to the ends of a closed interval. So a
graph over a `C¹` curve of labels is a future causal piece as soon as `|x'| ≤ n` holds in the open
interval. If every point of `[a,b]` is the end of a causal piece on either side, a supremum argument
gives a finite causal subdivision of `[a,b]`.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Showcase.Global

open Causal (Future Piece Pieces)
open Harmonic (X)
open Temporal (Leaf Parametrization Space)

local notation "S₃" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)

section Curves

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ : ℝ → M} {a b : ℝ}

/-- One-sided causal pieces at every point give a finite subdivision. -/
theorem pieces_of_local (hab : a < b)
    (hl : ∀ s ∈ Ioc a b, ∃ r < s, Piece I g T γ r s)
    (hr : ∀ s ∈ Ico a b, ∃ r > s, Piece I g T γ s r) : Pieces I g T γ a b := by
  let Z : Set ℝ := {s | s ∈ Icc a b ∧ (s = a ∨ Pieces I g T γ a s)}
  have ha : a ∈ Z := ⟨left_mem_Icc.mpr hab.le,.inl rfl⟩
  have hZ : BddAbove Z := ⟨b,fun s hs => hs.1.2⟩
  obtain ⟨σ,hσ⟩ : ∃ σ, IsLUB Z σ := ⟨_,isLUB_csSup ⟨a,ha⟩ hZ⟩
  have hσa : a ≤ σ := hσ.1 ha
  have hσb : σ ≤ b := hσ.2 fun s hs => hs.1.2
  -- the supremum is attained
  have hm : σ = a ∨ Pieces I g T γ a σ := by
    rcases hσa.eq_or_lt with he | hlt
    · exact .inl he.symm
    right
    obtain ⟨r,hrσ,hp⟩ := hl σ ⟨hlt,hσb⟩
    obtain ⟨z,hz,hzr,hzσ⟩ := hσ.exists_between (max_lt hrσ hlt)
    have hza : a < z := (le_max_right r a).trans_lt hzr
    have hz' : Pieces I g T γ a z := hz.2.resolve_left hza.ne'
    rcases hzσ.eq_or_lt with he | hzl
    · exact he ▸ hz'
    · exact .append hz' (.single (hp.mono ((le_max_left r a).trans hzr.le) le_rfl hzl))
  rcases hσb.eq_or_lt with he | hlt
  · subst he
    exact hm.resolve_left hab.ne'
  -- otherwise the piece on the right extends the subdivision
  exfalso
  obtain ⟨r,hr',hp⟩ := hr σ ⟨hσa,hlt⟩
  have hz : σ < min r b := lt_min hr' hlt
  have hq : Piece I g T γ σ (min r b) := hp.mono le_rfl (min_le_left r b) hz
  have hZ' : min r b ∈ Z := by
    refine ⟨⟨hσa.trans hz.le,min_le_right r b⟩,.inr ?_⟩
    rcases hm with h₀ | h₀
    · subst h₀
      exact .single hq
    · exact .append h₀ (.single hq)
  exact (hσ.1 hZ').not_gt hz

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]

/-- The square of the velocity of a `C¹` curve is continuous up to both ends. -/
theorem speed_continuousOn (hg : SmoothMetric I g) (hab : a < b)
    (hγ : ContMDiffOn R₁ I 1 γ (Icc a b)) :
    ContinuousOn (fun s => g (γ s) (mfderivWithin R₁ I γ (Icc a b) s (1:ℝ))
      (mfderivWithin R₁ I γ (Icc a b) s (1:ℝ))) (Icc a b) := by
  intro s hs
  have hu := uniqueDiffOn_Icc hab
  obtain ⟨G,U,hG⟩ := hg.local_extension (γ s) (γ s) (mem_extChartAt_source (γ s))
  let y : ℝ → E := extChartAt I (γ s) ∘ γ
  have hy : ContDiffWithinAt ℝ 1 y (Icc a b) s :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffWithinAt_iff_target.mp (hγ s hs)).2
  have hy' : ContinuousWithinAt (derivWithin y (Icc a b)) (Icc a b) s :=
    (hy.continuousWithinAt_fderivWithin hu one_ne_zero hs).clm_apply continuousWithinAt_const
  have hGy : ContinuousWithinAt (fun r => G (y r)) (Icc a b) s :=
    ContinuousAt.comp_continuousWithinAt (f := y)
      (hG.metric.smooth.continuousOn.continuousAt (hG.metric.isOpen.mem_nhds hG.mem))
      hy.continuousWithinAt
  have hQ := (hGy.clm_apply hy').clm_apply hy'
  have hsource : ∀ᶠ r in 𝓝[Icc a b] s, γ r ∈ (extChartAt I (γ s)).source :=
    (hγ s hs).continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (γ s))
  have hUr : ∀ᶠ r in 𝓝[Icc a b] s, y r ∈ U :=
    hy.continuousWithinAt.preimage_mem_nhdsWithin (hG.metric.isOpen.mem_nhds hG.mem)
  refine hQ.congr_of_eventuallyEq_of_mem ?_ hs
  filter_upwards [hsource,hUr,self_mem_nhdsWithin] with r h₁ h₂ hr
  have hd := Temporal.chart_derivWithin (J := Time.Domain.closedInterval hab) hγ hr h₁
  have he : derivWithin y (Icc a b) r =
      chartD I (γ s) (γ r) (mfderivWithin R₁ I γ (Icc a b) r (1:ℝ)) := hd.derivWithin (hu r hr)
  rw [he]
  exact (hG.eval h₁ h₂ _ _).symm

end Curves

section Graphs

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold S₃ ∞ N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} (P : Parametrization I g J t F)
    [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]

include P

/-- The graph over a `C¹` curve with `|x'| ≤ n` in the open interval is a causal piece. -/
theorem graph_piece_of_interior (h : Space I g J t) {a b : ℝ} (hab : a < b)
    (hK : Icc a b ⊆ interior J.carrier) {x : ℝ → N} (hx : ContMDiffOn R₁ S₃ 1 x (Icc a b))
    (hb : ∀ s ∈ Ioo a b, P.metric s (x s) (mfderiv R₁ S₃ x s (1:ℝ)) (mfderiv R₁ S₃ x s (1:ℝ)) ≤
      lapse I g t (F (s,x s)) ^ 2) :
    Piece I g (normal I g t) (fun s => F (s,x s)) a b := by
  refine (graph_piece_iff P h hab hK).mpr ⟨hx,?_⟩
  have hq (s : ℝ) (hs : s ∈ Icc a b) :
      g (F (s,x s)) (mfderivWithin R₁ I (fun r => F (r,x r)) (Icc a b) s (1:ℝ))
        (mfderivWithin R₁ I (fun r => F (r,x r)) (Icc a b) s (1:ℝ)) =
      -(lapse I g t (F (s,x s))) ^ 2 * 1 * 1 +
        P.metric s (x s) (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ))
          (mfderivWithin R₁ S₃ x (Icc a b) s (1:ℝ)) := by
    rw [graph_deriv P (hK hs) (hx.mdifferentiableOn one_ne_zero s hs)
      ((uniqueDiffOn_Icc hab).uniqueMDiffOn s hs)]
    exact P.product_pair h ⟨s,interior_subset (hK hs)⟩ (x s) 1 1 _ _
  have hc := speed_continuousOn h.slab.metric.toSmoothMetric hab (graph_contMDiffOn P hK hx)
  rw [← closure_Ioo hab.ne] at hc
  intro s hs
  have hle := le_on_closure (g := fun _ => (0:ℝ)) (fun r hr => by
    have hr' := Ioo_subset_Icc_self hr
    have hb' := hb r hr
    rw [closure_Ioo hab.ne,hq r hr',mfderivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    linarith) hc continuousOn_const (show s ∈ closure (Ioo a b) by rwa [closure_Ioo hab.ne])
  rw [closure_Ioo hab.ne,hq s hs] at hle
  linarith

end Graphs

end Curvature.Showcase.Global
