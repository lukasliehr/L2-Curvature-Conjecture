import Curvature.Initial.Annulus.Auxiliary.Annulus
import Curvature.Initial.Annulus.Auxiliary.Cartesian
import Curvature.Initial.Annulus.Auxiliary.Defects
import Curvature.Initial.Annulus.Auxiliary.Geometric
import Curvature.Initial.Annulus.Auxiliary.Constraints

/-!
# The normalized auxiliary data

Lemma 46.3, `st:initial-defects:aux`. Fix the two low constants
with only the cutoff, the physical low bound and the third-order
annulus constant in scope. At any order m the annulus estimate
uses only m, the cutoff and the corresponding annulus constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Extension.Classical (Choices Setup)

theorem uniform (χ : Cutoff) (C M : ℝ) (hC : 1 ≤ C) :
    ∃ CD CH : ℝ, 1 ≤ CD ∧ 1 ≤ CH ∧ ∀ {c : Choices} {S : Setup c} (p : Parameters S),
      p.cut = χ → p.W.C = C → p.W.Cm 3 = M → ∀ D : CutoffInput p,
      Result CD CH D.d.η.toReal (fun m => L χ m (p.W.Cm m)) D.h D.l D.g D.k := by
  obtain ⟨CD,hD,hd⟩ := defects (L χ 3 M) (L_ge ..)
  obtain ⟨K,hK,hk⟩ := cartesian C (L χ 3 M) hC (L_ge ..)
  obtain ⟨A,hA,ha⟩ := geometric
  let CH := max K (A*K*(1+K))
  have hk' : K ≤ CH := le_max_left _ _
  have ha' : A*K*(1+K) ≤ CH := le_max_right _ _
  refine ⟨CD,CH,hD,hK.trans hk',?_⟩
  intro c S p hχ hC' hM D
  have ht := annular D 3
  rw [hχ,hM] at ht
  have he := elliptic D
  have he' : 0 ≤ D.d.η.toReal := ENNReal.toReal_nonneg
  have h₀ := zero_le_one.trans hK
  obtain ⟨hn,hp⟩ := hd he he' (size_one D) ht (vanish D)
  have hc := hk D hC' ht
  refine ⟨D.graph_data,he,fun _ hx => D.outer hx,fun _ hx => D.inner hx,D.trace,
    vanish D,hn,hp,hc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk' he')),
    (ha he (mul_nonneg h₀ he') hc).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hs : K * D.d.η.toReal ≤ K := mul_le_of_le_one_right h₀ (size_one D)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs)
      (mul_nonneg (zero_le_one.trans hA) (mul_nonneg h₀ he'))) ?_
    exact le_trans (le_of_eq (show A * (K * D.d.η.toReal) * (1+K) =
      A*K*(1+K) * D.d.η.toReal by ring)) (mul_le_mul_of_nonneg_right ha' he')
  intro m
  rw [← hχ]
  exact annular D m

theorem auxiliary {c : Choices} {S : Setup c} (p : Parameters S) :
    ∃ (CD CH : ℝ) (L : ℕ → ℝ), 1 ≤ CD ∧ 1 ≤ CH ∧ (∀ m, 1 ≤ L m) ∧
      ∀ D : CutoffInput p, Result CD CH D.d.η.toReal L D.h D.l D.g D.k := by
  obtain ⟨CD,CH,hd,hh,h⟩ := uniform p.cut p.W.C (p.W.Cm 3) p.W.ge_one
  exact ⟨CD,CH,fun m => L p.cut m (p.W.Cm m),hd,hh,fun m => L_ge ..,h p rfl rfl rfl⟩

end Curvature.Initial.Annulus.Auxiliary
