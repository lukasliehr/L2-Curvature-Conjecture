import Curvature.Optical.CutRows

/-!
# Screen identities on all optical cuts through the caps

For `st:a16-null-curvature:cap` contract the geometric equations with
the vacuum traces. Each contraction is independent of the orthonormal
basis used to evaluate it. The coordinate equation uses a smooth frame
and an ordered coordinate pair positive for the same induced area.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation CutLevel CutRows Atlas
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] CutLevel.finite

namespace CutLevel

variable {C : CutLevel E M} {v : ℝ} {p : C.level v}
    {s : Screen V} {L : C.Lift p s} {o : Orientation ℝ V Slot}
    {e e' : Basis (Fin 2) ℝ (C.tangent p)}

/-- The four tensor identities in the cap equations. Both vector rows
are identities on every tangent argument. -/
structure Identities (L : C.Lift p s) (o : Orientation ℝ V Slot)
    (r : C.Signed p) (f : Fields C v) (e : Basis (Fin 2) ℝ (C.tangent p)) : Prop where
  rho : r.rho = -C.K p e + C.pairing f.χ f.χBar p / 2 -
    C.trace f.χ p * C.trace f.χBar p / 2
  sigma : r.sigma = L.curl o f.κ e +
    (∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) * bilinear (f.χ p) (e i) (e k) *
      bilinear (f.χBar p) (e j) (e k)) / 2
  curl : L.curl o f.κ e = L.curl o f.ζ e
  beta : ∀ x, r.beta x = -C.div f.χ p e x + C.dP (C.trace f.χ) p x +
    C.trace f.χ p * oneFormEquiv _ (f.κ p) x - C.dot f.χ f.κ p x
  betaBar : ∀ x, r.betaBar x = C.div f.χBar p e x - C.dP (C.trace f.χBar) p x +
    C.trace f.χBar p * oneFormEquiv _ (f.κ p) x - C.dot f.χBar f.κ p x

theorem identities_of_contractions {F : Tensor V 0 4} {f : Fields C v}
    (h : Contractions L o F f e) (he : L.PositiveFrame o e) (hw : Bel.IsWeyl s.flat F) :
    Identities L o (L.signed o F) f e := by
  refine ⟨?_,h.ricci,h.curl,fun x => ?_,fun x => ?_⟩
  · linarith only [h.gauss]
  · have hx := (signed_traces he hw x).1
    rw [h.outgoing] at hx
    linarith only [hx]
  · have hx := (signed_traces he hw x).2
    rw [h.incoming] at hx
    linarith only [hx]

theorem Identities.change_basis {r : C.Signed p} {f : Fields C v}
    (h : Identities L o r f e) (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    (he' : Observer.OrthoFrame (C.γ v p).toBilinForm e') :
    Identities L o r f e' := by
  refine ⟨?_,?_,?_,fun x => ?_,fun x => ?_⟩
  · rw [← C.K_eq he he',h.rho]
  · rw [← L.curl_eq he he',← L.epsilon_sum_eq he he',h.sigma]
  · rw [← L.curl_eq he he',← L.curl_eq he he',h.curl]
  · rw [← C.div_eq he he',h.beta]
  · rw [← C.div_eq he he',h.betaBar]

/-- The area chosen by a positive orthonormal frame agrees with the
one induced by the two normals in the volume form. -/
theorem area_of_frame {W : Set (C.level v)} :
    letI := (C.embedded v).charted
    letI := (C.embedded v).manifold
    ∀ B : Surface.Frame (C.γ v) W, p ∈ W → L.ε o (B.e 0 p) (B.e 1 p) = 1 →
      ∀ x y, L.ε o x y = B.area p x y := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  intro B hp ho x y
  obtain ⟨b,hb,hb'⟩ := B.basis_at hp
  have he : L.PositiveFrame o b := ⟨hb,by rw [hb',hb',ho]⟩
  have h (i j) : L.ε o (B.e i p) (B.e j p) = Bel.Null.J i j := by
    rw [← hb',← hb']
    exact area_eq he i j
  conv_lhs => rw [B.expand hp x,B.expand hp y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,h]
  norm_num [Surface.Frame.area,Bel.Null.J]
  ring

/-- Last row of `st:a16-null-curvature:cap-rows`. Positivity is only
needed at the evaluation point. The Gaussian curvature may be taken
in any orthonormal basis there. -/
theorem rotation_equation (he : Observer.OrthoFrame (C.γ v p).toBilinForm e)
    {W : Set (C.level v)} :
    letI := (C.embedded v).charted
    letI := (C.embedded v).manifold
    ∀ B : Surface.Frame (C.γ v) W, p ∈ W → L.ε o (B.e 0 p) (B.e 1 p) = 1 →
      ∀ χ ∈ maximalAtlas 𝓘(ℝ,Plane) ∞ (C.level v), p ∈ χ.source →
      ∀ b : Basis (Fin 2) ℝ Plane,
      0 < L.ε o (constantField χ (b 0) p) (constantField χ (b 1) p) →
      Real.sqrt (Chart.gram (coefficients χ (C.γ v) (χ p)) b).det * C.K p e =
        -fderiv ℝ (B.ΓIn χ (b 1)) (χ p) (b 0) + fderiv ℝ (B.ΓIn χ (b 0)) (χ p) (b 1) := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  intro B hp ho χ hχ hx b hb
  obtain ⟨d,hd,hd'⟩ := B.basis_at hp
  have hk : C.K p e = B.K p := by
    rw [C.K_eq he hd,K,Surface.Frame.K,hd',hd']
  rw [area_of_frame B hp ho,B.area_coordinates hχ hx hp b] at hb
  have hs : Real.sign (B.components χ b (χ p)).det = 1 := by
    have H := pos_of_mul_pos_left hb (Real.sqrt_nonneg _)
    rcases Real.sign_apply_eq (B.components χ b (χ p)).det with h|h|h <;> linarith
  have h := B.coordinates hχ hx hp b
  rw [hs,neg_one_mul,hk.symm] at h
  linarith only [h]

end CutLevel

namespace Negative.Cut

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} (K : f.Cut t v)
    (p : (f.cutLevel t).level v)

theorem identities {e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p)}
    (he : Observer.OrthoFrame ((f.cutLevel t).γ v p).toBilinForm e) :
    letI := tangent_finite 𝓘(ℝ,ℝ × E) (t,p.val)
    Identities (f.cutLift t p) (K.orientation.fibre (t,p.val)) (K.signed p) K.fields e := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) (t,p.val)
  obtain ⟨b,hb⟩ := K.basis p
  exact (identities_of_contractions (K.contractions p hb) hb (f.weyl _)).change_basis hb.1 he

end Negative.Cut

namespace ClosedData.Cut

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} (K : d.Cut ht v)
    (p : (d.cutLevel ht).level v)

theorem identities {e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)}
    (he : Observer.OrthoFrame ((d.cutLevel ht).γ v p).toBilinForm e) :
    letI := tangent_finite 𝓘(ℝ,E) p.val
    Identities (d.cutLift ht p) (K.orientation.fibre (t,p.val)) (K.signed p) K.fields e := by
  letI := tangent_finite 𝓘(ℝ,E) p.val
  obtain ⟨b,hb⟩ := K.basis p
  exact (identities_of_contractions (K.contractions p hb) hb
    (d.cutCurvature_weyl (d.cut_mem ht p))).change_basis hb.1 he

end ClosedData.Cut
end Curvature.Optical
