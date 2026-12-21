import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Geometry.RicciFrames
import Curvature.Geometry.RicciPolynomial.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# The timelike normal and a spatial coordinate frame

For `st:fd010-1:normal-second-form`, adjoin the normal to the coordinate
vectors. The spatial block in this basis is the actual Gram matrix G.
Compute its contribution to the Ricci trace using the same coefficients
as in the orthogonal decomposition.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Matrix
noncomputable section

namespace Curvature.NormalEvolution
open Chart RicciCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {p : M}


private theorem ricci_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I p)) (T : TangentSpace I p) :
    hg.ricciValue p T T = ∑ i, b.repr (hg.mixed p (b i) T T) i := by
  obtain ⟨_,hP⟩ := hg.representative_spec p
  obtain ⟨L,hL⟩ := chartD_invertible I hP.source
  let c := b.map L.toLinearEquiv
  let B := ricciEnd (hg.representative p) (extChartAt I p p) (chartD I p p T) (chartD I p p T)
  change traceL B = _
  rw [traceL_eq_sum B c]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : B (c i) = L (hg.mixed p (b i) T T) := by
    change B (L.toLinearEquiv (b i)) = L _
    have hl (v) : L.toLinearEquiv v = chartD I p p v := DFunLike.congr_fun hL v
    rw [hl, show L (hg.mixed p (b i) T T) = _ from DFunLike.congr_fun hL _,
      SmoothMetric.mixed, (chartD_invertible I hP.source).self_apply_inverse]
    rfl
  rw [he]
  change (b.map L.toLinearEquiv).repr (L.toLinearEquiv _) i = _
  simp

variable {d : ℕ} {T : TangentSpace I p} {v : Fin d → TangentSpace I p} {G : Mat d}
    (hd : finrank ℝ E = d + 1) (hu : g p T T = -1)
    (ho : ∀ i, g p T (v i) = 0) (hG : G.PosDef) (he : ∀ i j, G i j = g p (v i) (v j))

private def frame (T : TangentSpace I p) (v : Fin d → TangentSpace I p)
    (i : Option (Fin d)) := i.elim T v

include hg hu ho hG he

omit [IsManifold I ∞ M] in
private theorem coefficients (a : Option (Fin d) → ℝ) (w : TangentSpace I p)
    (hw : ∑ i, a i • frame T v i = w) :
    a none = -g p w T ∧ ∀ j, a (some j) = ∑ i, G⁻¹ i j * g p w (v i) := by
  have ht (i) : g p (v i) T = 0 := (hg.symm _ _ _).trans (ho i)
  have he' (i) : g p w (v i) = ∑ k, a (some k) * G k i := by
    rw [← hw,Fintype.sum_option]
    simp only [frame,Option.elim_none,Option.elim_some,map_add,map_sum,map_smul,
      add_apply,sum_apply,smul_apply,smul_eq_mul,← he,ho,mul_zero,zero_add]
  constructor
  · rw [← hw,Fintype.sum_option]
    simp [frame,map_sum,sum_apply,ht,hu]
  intro j
  simp_rw [he',Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  have hh : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  calc
    _ = ∑ k, a (some k) * (G * G⁻¹) k j := by
      simp only [Matrix.mul_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = a (some j) := by simp [hh,Matrix.one_apply]

include hd

private theorem frame_basis :
    ∃ b : Basis (Option (Fin d)) ℝ (TangentSpace I p), ⇑b = frame T v := by
  letI := tangent_finite I p
  have hl : LinearIndependent ℝ (frame T v) := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    obtain ⟨h₀,h₁⟩ := coefficients hg hu ho hG he a 0 ha
    cases i with
    | none => simpa using h₀
    | some j => simpa using h₁ j
  have hn : Fintype.card (Option (Fin d)) = finrank ℝ (TangentSpace I p) := by
    rw [Fintype.card_option,Fintype.card_fin,tangent_finrank,hd]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hl hn,
    coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩

theorem frame_decomposition (w : TangentSpace I p) (hw : g p w T = 0) :
    w = ∑ i, ∑ j, (G⁻¹ i j * g p w (v i)) • v j := by
  obtain ⟨b,hb⟩ := frame_basis hg hd hu ho hG he
  have h := b.sum_repr w
  rw [hb] at h
  obtain ⟨h₀,h₁⟩ := coefficients hg hu ho hG he _ w h
  rw [Fintype.sum_option, h₀,hw,neg_zero,zero_smul,zero_add] at h
  rw [Finset.sum_comm]
  simpa only [h₁,Finset.sum_smul,frame,Option.elim_some] using h.symm

theorem electric_trace :
    (∑ i, ∑ j, G⁻¹ i j * hg.four p T (v i) T (v j)) = hg.ricciValue p T T := by
  obtain ⟨b,hb⟩ := frame_basis hg hd hu ho hG he
  have h (w : TangentSpace I p) := coefficients hg hu ho hG he (fun i => b.repr w i) w
    (by rw [← hb]; exact b.sum_repr w)
  rw [ricci_frame hg b T,Fintype.sum_option]
  have h₀ : b.repr (hg.mixed p (b none) T T) none = 0 := by
    rw [(h _).1, hb,show frame T v none = T from rfl,← hg.lower_mixed]
    linarith only [hg.four_swap_first T T T T]
  rw [h₀,zero_add,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h _).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb, show frame T v (some j) = v j from rfl,← hg.lower_mixed,
    hg.pair_symmetry T (v i),hg.four_swap_first T (v j),hg.four_swap_last (v j) T,neg_neg]

end Curvature.NormalEvolution
