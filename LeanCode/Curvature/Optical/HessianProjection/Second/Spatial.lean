import Curvature.Optical.HessianProjection.Second.Angles
import Curvature.Optical.HessianProjection.Second.Frame

/-!
# One spatial vector for the commutator and the coefficient

The identities of Lemma `st:fd137-2:spatial-monomials`. Where the normals differ put `D = N-N'`,
`Z = [L',U]-g(ℓ,U)L'`, `H = τ'-d'-2L'q/q`, `X' = (d_{P'}G)^♯` and `M = g(Z+HU,X')/q²`. Then
`[L',U]G + H U(G) = g(ℓ,U)L'G + q²M`, and `M` is an explicit combination of `χ`, `χ'`, `ζ`, `k`, `ℓ`
and the scalars `d`, `d'`, `τ'`. The derivation uses only the two jets at the point. It is given for
two arbitrary smooth functions with `Tu = |∇u| > 0` and for two angles of a phase family. The second
function may be any function which is differentiated at the point.
-/

open Filter Module Set Manifold IsManifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

namespace HessianProjection.Second

open AngularGeometry (Jet)
open AngularGeometry.Jet
open Coarea (NullSetting)

/-! ### Two jets -/

section Jets

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Fields

variable (j j' : Jet W) (a : W →L[ℝ] ℝ) (τ' : ℝ)

/-- The dual `X' = (a ∘ Π')^♯` of the restriction of a covector to the second screen. -/
def pairX : W := j'.sharp (a.comp j'.proj)

/-- The coefficient `H = τ'-d'-2L'q/q`. -/
def pairH : ℝ := τ' - j'.d - 2 * pairDq j j' j'.L / pairQ j j'

/-- The scalar `M = g(Z+HU,X')/q²`. -/
def pairM : ℝ :=
  j.g (pairZ j j' + pairH j j' τ' • pairU j j') (pairX j' a) / pairQ j j' ^ 2

end Fields

variable {j j' : Jet W} (h : j.Laws) (h' : j'.Laws) (m : Matched j j') (a : W →L[ℝ] ℝ) (τ' : ℝ)
include h h' m

/-- The pairings with `X'`. The projection to the second screen may be dropped. -/
theorem pairX_rules : (∀ Y, j.g Y (pairX j' a) = a (j'.proj Y)) ∧
    (∀ Y, j.g (j'.proj Y) (pairX j' a) = j.g Y (pairX j' a)) ∧
    (∀ b : W →L[ℝ] ℝ, j.g (j.sharp b) (pairX j' a) = b (pairX j' a)) ∧
    (∀ b : W →L[ℝ] ℝ, j.g (j'.sharp b) (pairX j' a) = b (pairX j' a)) ∧
    j'.proj (pairX j' a) = pairX j' a ∧ j.g (pairX j' a) j.T = 0 ∧
    j.g (pairX j' a) j'.N = 0 := by
  have h₁ (Y : W) : j.g Y (pairX j' a) = a (j'.proj Y) := by
    rw [h.symm,← m.g]
    exact h'.sharp_pair _ Y
  have h₂ : j'.proj (pairX j' a) = pairX j' a :=
    h'.sharp_proj fun X => congrArg a (h'.proj_proj X)
  refine ⟨h₁,fun Y => ?_,fun b => h.sharp_pair b _,fun b => ?_,h₂,?_,?_⟩
  · rw [h₁,h₁,h'.proj_proj]
  · rw [← m.g]
    exact h'.sharp_pair _ _
  · rw [← h₂,← m.g,← m.T]
    exact h'.pair_T _
  · rw [← h₂,← m.g]
    exact h'.pair_N _

/-- `a([L',U]) + H a(U) = g(ℓ,U)a(L') + q²M`. -/
theorem pair_combined (hq : pairQ j j' ≠ 0) :
    a (pairBracket j j') + pairH j j' τ' * a (pairU j j') =
      j.dn (pairU j j') * a j'.L + pairQ j j' ^ 2 * pairM j j' a τ' := by
  have hX := (pairX_rules h h' m a).1
  have hZ : j.g (pairZ j j') (pairX j' a) = a (pairZ j j') := by
    rw [hX,(pairZ_screen h h' m).1]
  have hU : j.g (pairU j j') (pairX j' a) = a (pairU j j') := by
    rw [hX,(pair_screens h h' m).1]
  rw [pairM,mul_div_cancel₀ _ (pow_ne_zero 2 hq),pair_bracket h h' m]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hZ,hU]
  ring

/-- The formula for `M`, with `D = N-N'` and `ℓ = D_TT`. -/
theorem pairM_eq (hq : pairQ j j' ≠ 0) :
    let U := pairU j j'
    let V := pairV j j'
    let q := pairQ j j'
    let X := pairX j' a
    pairM j j' a τ' = ((τ' + j.d + j'.d) * j.g U X + j.chi V X - j'.chi U X) / q ^ 2 -
      2 * j.chi V V * j.g U X / q ^ 3 +
      (2 * j.zeta V - j.k j.N (j.N - j'.N)) * j.g U X / q ^ 2 +
      (j.g (j.DT j.T) X - j.k j'.N X - j.zeta X) / q := by
  intro U V q X
  obtain ⟨-,hp,hs,hs',-⟩ := pairX_rules h h' m a
  have hk : j.kappa V + q * j.k j.N j.N = -j.k j.N (j.N - j'.N) := by
    change j.kappa (pairV j j') + pairQ j j' * _ = _
    rw [kappa_apply,(pair_screens h h' m).2.1,pairV,pairQ]
    simp only [map_sub,map_smul,smul_eq_mul]
    ring
  have hZ : j.g (pairZ j j') X = -(j.d * j.g U X) + j.chi V X - j'.chi U X -
      j.kappa V * j.g U X - q * j.zeta X - q * j.k j.N j.N * j.g U X +
      q * (j.g (j.DT j.T) X - j.k j'.N X) := by
    change j.g (pairZ j j') (pairX j' a) = _
    rw [pairZ]
    simp only [map_add,map_sub,map_neg,map_smul,add_apply,sub_apply,neg_apply,smul_apply,
      smul_eq_mul]
    have h₁ := hp (j.sharp (j.chi (pairV j j')))
    have h₂ := hp (j.sharp j.zeta)
    have h₃ := hp (j.DT j.T)
    have h₄ := hp (j.sharp (j.k j'.N))
    rw [hs] at h₁ h₂ h₄
    rw [h₁,h₂,h₃,h₄,hs']
  have hH : pairH j j' τ' = τ' + 2 * j.d + j'.d - 2 * j.chi V V / q +
      2 * (j.zeta V + j.kappa V) + 2 * q * j.k j.N j.N := by
    rw [pairH,mul_div_assoc,pair_quotient h h' m hq]
    ring
  have hc : pairH j j' τ' = τ' + 2 * j.d + j'.d - 2 * j.chi V V / q + 2 * j.zeta V +
      j.kappa V + q * j.k j.N j.N - j.k j.N (j.N - j'.N) := by
    rw [hH]
    linear_combination hk
  have hq' : q ≠ 0 := hq
  change j.g (pairZ j j' + pairH j j' τ' • U) X / q ^ 2 = _
  rw [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hZ,hc]
  field_simp
  ring

end Jets

/-! ### Two arbitrary functions -/

section Functions

variable {E V₀ H₀ M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E H₀} [ChartedSpace H₀ M] [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t u u' : M → ℝ} {P : J → Type*} [∀ r, TopologicalSpace (P r)]
    [∀ r, ChartedSpace V₀ (P r)] {j : ∀ r, P r → M}
    (h : NullSetting (V := V₀) I g J t P j u) (h' : NullSetting (V := V₀) I g J t P j u')
    (G : M → ℝ) (p : M)

/-- The vector `X' = (d_{P'}G)^♯` of the second screen. -/
def secondX : TangentSpace I p := raise h' p ((mvfderiv I G p).comp (screenProj h' p))

/-- The coefficient `H = τ'-d'-2L'q/q` with `τ' = tr_{P'}χ'`. -/
def secondH : ℝ := h'.tau p - (jet h' p).d -
  2 * mvfderiv I (Pair.q h h') p (h'.L p) / Pair.q h h' p

/-- The scalar `M = g(Z+HU,X')/q²`. -/
def secondM : ℝ := g p (secondZ h h' p + secondH h h' p • Pair.T h h' p) (secondX h' G p) /
  Pair.q h h' p ^ 2

/-- **Lemma `st:fd137-2:spatial-monomials`**, the identities for two arbitrary smooth functions with
`Tu = |∇u| > 0` and `Tu' = |∇u'| > 0`. The vector called `U` in the text is `Pair.T`. -/
theorem second_spatial (ho : h.Optical) (ho' : h'.Optical) (hN : h.N p ≠ h'.N p) :
    let U := Pair.T h h' p
    let V := Pair.V h h' p
    let q := Pair.q h h' p
    let X := secondX h' G p
    let j₀ := jet h p
    let j₁ := jet h' p
    mvfderiv I G p (mlieBracket I h'.L (Pair.T h h') p) + secondH h h' p * mvfderiv I G p U =
      g p (lapseGradient h p) U * mvfderiv I G p (h'.L p) + q ^ 2 * secondM h h' G p ∧
    secondM h h' G p =
      ((h'.tau p + j₀.d + j₁.d) * g p U X + j₀.chi V X - j₁.chi U X) / q ^ 2 -
      2 * j₀.chi V V * g p U X / q ^ 3 +
      (2 * j₀.zeta V - j₀.k (h.N p) (h.N p - h'.N p)) * g p U X / q ^ 2 +
      (g p (lapseGradient h p) X - j₀.k (h'.N p) X - j₀.zeta X) / q := by
  have hq := ((pair_negative h h' p).2 hN).ne
  have l := jet_laws h ho p
  have l' := jet_laws h' ho' p
  have m := matched h h' p
  have ht : (jet h p).DT (jet h p).T = lapseGradient h p := (frame_rules h ho p).time_time
  have hH : secondH h h' p = pairH (jet h p) (jet h' p) (h'.tau p) := by
    rw [secondH,q_deriv]
    rfl
  have hM : secondM h h' G p =
      pairM (W := E) (jet h p) (jet h' p) (mvfderiv I G p) (h'.tau p) := by
    rw [secondM,secondZ_jets h h' ho,hH]
    rfl
  refine ⟨?_,?_⟩
  · have h₁ := pair_combined (W := E) l l' m (mvfderiv I G p) (h'.tau p) hq
    rw [hM,hH,commutator_jets,lapse_pair h p (Pair.spatial h h' p).1]
    exact h₁
  · have h₁ := pairM_eq (W := E) l l' m (mvfderiv I G p) (h'.tau p) hq
    rw [ht] at h₁
    rw [hM]
    exact h₁

end Functions
end HessianProjection.Second

/-! ### Two angles -/

namespace Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open HessianProjection.Second

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

section Fields

variable (f : ℝ × M → ℝ) (p : ℝ × M) (θ θ' : A)

/-- The vector `X = (d_Pf)^♯` of the screen of the angle `θ`. -/
def screenDual : E := raise D p (screenD P p θ f)

/-- The coefficient `H = τ'-d'-2L'q/q` with `τ' = tr_{P'}χ'`. -/
def transportH : ℝ := tau P p θ' - nonaffinity P p θ' - 2 * transportQ P p θ θ' / q P p θ θ'

/-- The scalar `M = g_t(Z+HU,X')/q²`. -/
def spatialM : ℝ := D.slice p (commutatorZ P p θ θ' + transportH P p θ θ' • U P p θ θ')
  (screenDual P f p θ') / q P p θ θ' ^ 2

end Fields

variable (f : ℝ × M → ℝ) {p : ℝ × M} {θ θ' : A} [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)
include hp hθ hθ'

omit hθ in
/-- `X'` is the dual of the two jets. -/
theorem screenDual_jets : pairX (P.jet p θ') (diff J f p) = ((0:ℝ),screenDual P f p θ') := by
  refine (sharp_spatial P hp hθ' ?_).trans ?_
  · change diff J f p ((P.jet p θ').proj (P.jet p θ').T) = 0
    rw [(P.laws hp hθ').proj_T,map_zero]
  · refine Prod.ext rfl (congrArg (raise D p) (ContinuousLinearMap.ext fun Y => ?_))
    change diff J f p (P.proj p θ' (0,Y)) = diff J f p (0,projN P p θ' Y)
    rw [proj_slice]

/-- **Lemma `st:fd137-2:spatial-monomials`**, the identities for two angles of a positive phase
family on `J × Σ`. The normals `N`, `N'`, the vectors `U`, `V`, `X'` and `D = N-N'` are vectors of
the slice, `ℓ = ∇log n`, and the tensors are extended by projection from their own screens. The
commutator is `[L',U] = g_t(ℓ,U)L'+Z`. -/
theorem angles_spatial (hN : PhaseSlab.normal P p θ ≠ PhaseSlab.normal P p θ') :
    let u := U P p θ θ'
    let v := V P p θ θ'
    let r := q P p θ θ'
    let X := screenDual P f p θ'
    let n := PhaseSlab.normal P p θ
    let n' := PhaseSlab.normal P p θ'
    diff J f p (slabBracket J (fun r => P.L r θ') (fun r => ((0:ℝ),U P r θ θ')) p) +
        transportH P p θ θ' * diff J f p ((0:ℝ),u) =
      D.slice p (logGrad D p) u * diff J f p (P.L p θ') + r ^ 2 * spatialM P f p θ θ' ∧
    spatialM P f p θ θ' =
      ((tau P p θ' + nonaffinity P p θ + nonaffinity P p θ') * D.slice p u X +
        chi P p θ v X - chi P p θ' u X) / r ^ 2 -
      2 * chi P p θ v v * D.slice p u X / r ^ 3 +
      (2 * zeta P p θ v - D.k p n (n - n')) * D.slice p u X / r ^ 2 +
      (D.slice p (logGrad D p) X - D.k p n' X - zeta P p θ X) / r := by
  have hq : q P p θ θ' ≠ 0 := (q_negative P hp hθ hθ' hN).ne
  have l := P.laws hp hθ
  have l' := P.laws hp hθ'
  have m := angles_matched P (p := p) (θ := θ) (θ' := θ')
  obtain ⟨-,hQ,hU,hV⟩ := angles_pair P (p := p) (θ := θ) (θ' := θ')
  have hZ := angles_Z P hp hθ hθ'
  have hX := screenDual_jets P f hp hθ'
  have hD : pairDq (P.jet p θ) (P.jet p θ') (P.jet p θ').L = transportQ P p θ θ' :=
    (angles_derivatives P hp hθ hθ' (P.L p θ')).1.symm
  have hq' : pairQ (P.jet p θ) (P.jet p θ') ≠ 0 := by rwa [hQ]
  have hH : pairH (P.jet p θ) (P.jet p θ') (tau P p θ') = transportH P p θ θ' := by
    rw [pairH,hD,hQ]
    rfl
  have hg (Y Z : E) : (P.jet p θ).g ((0:ℝ),Y) ((0:ℝ),Z) = D.slice p Y Z := metric_spatial _ _
  have hs : ((0:ℝ),commutatorZ P p θ θ') + transportH P p θ θ' • ((0:ℝ),U P p θ θ') =
      ((0:ℝ),commutatorZ P p θ θ' + transportH P p θ θ' • U P p θ θ') :=
    Prod.ext (by simp) rfl
  have hM : pairM (P.jet p θ) (P.jet p θ') (diff J f p) (tau P p θ') =
      spatialM P f p θ θ' := by
    rw [pairM,hZ,hH,hU,hX,hQ,hs,hg]
    rfl
  have ht := time_acceleration P hp hθ
  have hn : (P.jet p θ).N - (P.jet p θ').N =
      ((0:ℝ),PhaseSlab.normal P p θ - PhaseSlab.normal P p θ') := Prod.ext (sub_zero _) rfl
  refine ⟨?_,?_⟩
  · have hb := (angles_frame P hp hθ hθ').1
    have h₁ := pair_combined l l' m (diff J f p) (tau P p θ') hq'
    rw [pair_bracket l l' m,hU,hZ,hH,hQ,hM] at h₁
    have hl : (P.jet p θ).dn ((0:ℝ),U P p θ θ') = D.slice p (logGrad D p) (U P p θ θ') :=
      (logGrad_pair hp _).symm
    rw [hl] at h₁
    rw [hb]
    exact h₁
  · have h₁ := pairM_eq l l' m (diff J f p) (tau P p θ') hq'
    simp only [] at h₁
    rw [hM,hU,hV,hQ,hX,ht,hn,hg,hg] at h₁
    exact h₁

end Canonical
end Curvature.Optical
