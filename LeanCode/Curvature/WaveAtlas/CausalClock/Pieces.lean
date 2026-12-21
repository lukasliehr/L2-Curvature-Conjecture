import Curvature.WaveAtlas.CausalClock.Inverse

/-!
# Causal pieces transported to the clock

A positive multiple of a future causal velocity is again a
future causal velocity. The chain rule uses the given closed
piece, including its endpoint at either side of a join.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {T : ∀ p : M, TangentSpace I p} {γ : ℝ → M}
    {D : Time.Domain} {t : M → ℝ} {a b c d : ℝ}

theorem Future.positive_smul {p : M} {V : TangentSpace I p}
    (h : Future I g T p V) {r : ℝ} (hr : 0 < r) : Future I g T p (r • V) := by
  refine ⟨smul_ne_zero hr.ne' h.nonzero,?_,?_⟩
  · rw [map_smul (g p),smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (mul_nonpos_of_nonneg_of_nonpos hr.le h.causal)
  · rw [map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg hr h.directed

theorem Piece.positive_comp (h : Piece I g T γ a b)
    {φ : ℝ → ℝ} (hc : c < d) (hs : ContDiffOn ℝ 1 φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc a b))
    (hp : ∀ u ∈ Icc c d, 0 < derivWithin φ (Icc c d) u) :
    Piece I g T (γ ∘ φ) c d := by
  have hφ := contMDiffOn_iff_contDiffOn.mpr hs
  refine ⟨hc,h.smooth.comp hφ hm,fun u hu => ?_⟩
  have hd := h.smooth.mdifferentiableOn (by simp) _ (hm hu)
  have he := hφ.mdifferentiableOn (by simp) _ hu
  rw [mfderivWithin_comp u hd he hm ((uniqueDiffOn_Icc hc).uniqueMDiffOn u hu)]
  let A : ℝ →L[ℝ] TangentSpace I (γ (φ u)) := mfderivWithin 𝓘(ℝ,ℝ) I γ (Icc a b) (φ u)
  change Future I g T (γ (φ u)) (A (mfderivWithin 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) φ (Icc c d) u (1:ℝ)))
  rw [mfderivWithin_eq_fderivWithin]
  have hh : A (derivWithin φ (Icc c d) u) = (derivWithin φ (Icc c d) u) • A (1:ℝ) := by
    rw [← map_smul]
    rw [smul_eq_mul,mul_one]
  change Future I g T (γ (φ u)) (A (derivWithin φ (Icc c d) u))
  rw [hh]
  exact (h.tangent _ (hm hu)).positive_smul (hp u hu)

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (hg : SmoothMetric I g) (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)
    (hn : ∀ p, clockSquare I g t p < 0)

include hg ht hn

theorem Piece.clock_positive (h : Piece I g (normal I g t) γ a b)
    {u : ℝ} (hu : u ∈ Icc a b) : 0 < derivWithin (t ∘ γ) (Icc a b) u := by
  have hs := h.smooth.mdifferentiableOn (by simp) u hu
  have he := mfderiv_comp_mfderivWithin u (ht.mdifferentiable (by simp) _) hs
    ((uniqueDiffOn_Icc h.lt).uniqueMDiffOn u hu)
  rw [mfderivWithin_eq_fderivWithin] at he
  rw [derivWithin,he]
  exact (h.tangent u hu).clock_pos hg (hn _)

theorem Piece.parametrize (h : Piece I g (normal I g t) γ a b)
    (e : Increasing D (t ∘ γ)) (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) :
    Piece I g (normal I g t) (γ ∘ e.inverse) (t (γ a)) (t (γ b)) := by
  have hs : ContDiffOn ℝ 1 (t ∘ γ) (Icc a b) :=
    contMDiffOn_iff_contDiffOn.mp (ht.comp_contMDiffOn h.smooth)
  obtain ⟨hc,hp⟩ := e.inverse_piece ha hb h.lt hs (fun _ hu => h.clock_positive hg ht hn hu)
  exact h.positive_comp (e.strict ha hb h.lt) hc (e.segment ha hb) hp

theorem Pieces.parametrize (h : Pieces I g (normal I g t) γ a b)
    (e : Increasing D (t ∘ γ)) (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) :
    Pieces I g (normal I g t) (γ ∘ e.inverse) (t (γ a)) (t (γ b)) := by
  induction h with
  | single h => exact .single (h.parametrize hg ht hn e ha hb)
  | append h₁ h₂ ih₁ ih₂ =>
    have hm := D.connected.out ha hb ⟨h₁.lt.le,h₂.lt.le⟩
    exact .append (ih₁ ha hm) (ih₂ hm hb)

theorem Curve.increasing (h : Curve I g (normal I g t) D γ) : Increasing D (t ∘ γ) :=
  ⟨ht.continuous.comp_continuousOn h.continuous,h.clock_strict hg ht hn⟩

theorem Curve.parametrize (h : Curve I g (normal I g t) D γ)
    (e : Increasing D (t ∘ γ)) :
    Curve I g (normal I g t) e.image (γ ∘ e.inverse) := by
  refine ⟨h.continuous.comp e.inverse_continuous (fun _ hv => e.mem hv),?_⟩
  intro u hu v hv huv
  have hp := h.pieces _ (e.mem hu) _ (e.mem hv) (e.inverse_strict hu hv huv)
  have he := hp.parametrize hg ht hn e (e.mem hu) (e.mem hv)
  rwa [show t (γ (e.inverse u)) = u from e.right hu,
    show t (γ (e.inverse v)) = v from e.right hv] at he

end Curvature.Causal
