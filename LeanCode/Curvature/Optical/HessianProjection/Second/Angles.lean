import Curvature.Optical.HessianProjection.AngleFields
import Curvature.Optical.HessianProjection.AngleFunctions
import Curvature.Optical.HessianProjection.Second.Bracket
import Curvature.Optical.HessianProjection.Second.TwoJets
import Curvature.Optical.HessianProjection.Torsion

/-!
# The frame for the second null adjoint on a normal slab

Lemma `st:p1-geometry:frame` in the fields of `st:PIV-B2:setting`, for two members of a positive
phase family on `J × Σ`. The fields `s, q, U, V, χ, ζ, k₁, d` are those of the two angles, the
tensors are extended by projection, and duals are taken in the slice metric. The time derivatives
at the included endpoints are one sided. Two arbitrary functions are the subject of
`HessianProjection.Second.second_frame`.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open Chart (Form Lin)
open HessianProjection.Second

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

section Fields

variable (p : ℝ × M) (θ θ' : A)

/-- The nonaffinity `d = k(N,N)-N(log n)`. -/
def nonaffinity : ℝ := (P.jet p θ).d

/-- The spatial part `Z` of `[L',U]`, the formula of the lemma. -/
def commutatorZ : E :=
  -(nonaffinity P p θ • U P p θ θ') + projN P p θ' (endo D p (chi P p θ) (V P p θ θ')) -
    endo D p (chi P p θ') (U P p θ θ') - k₁ P p θ (V P p θ θ') • U P p θ θ' -
    q P p θ θ' • projN P p θ' (raise D p (zeta P p θ)) -
    (q P p θ θ' * D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ)) • U P p θ θ' +
    q P p θ θ' • projN P p θ' (logGrad D p - raise D p (D.k p (PhaseSlab.normal P p θ')))

/-- `L'q`, the derivative along the primed generator. -/
def transportQ : ℝ := diff J (fun r => q P r θ θ') p (P.L p θ')

end Fields

variable {p : ℝ × M} {θ θ' : A}

theorem angles_matched : Matched (P.jet p θ) (P.jet p θ') := ⟨rfl,rfl,rfl,rfl⟩

/-- The pair fields of the two jets. -/
theorem angles_pair : pairS (P.jet p θ) (P.jet p θ') = s P p θ θ' ∧
    pairQ (P.jet p θ) (P.jet p θ') = q P p θ θ' ∧
    pairU (P.jet p θ) (P.jet p θ') = ((0:ℝ),U P p θ θ') ∧
    pairV (P.jet p θ) (P.jet p θ') = ((0:ℝ),V P p θ θ') := by
  have hs : pairS (P.jet p θ) (P.jet p θ') = s P p θ θ' := metric_spatial _ _
  refine ⟨hs,?_,?_,?_⟩
  · rw [pairQ,hs,q]
  · rw [pairU,hs]
    exact Prod.ext (show (0:ℝ) - s P p θ θ' • (0:ℝ) = 0 by simp) rfl
  · rw [pairV,hs]
    exact Prod.ext (show (0:ℝ) - s P p θ θ' • (0:ℝ) = 0 by simp) rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]
    (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) (hθ' : θ' ∈ O)

include hθ hθ' in
theorem smooth_q : SmoothFunction J E fun r => q P r θ θ' := fun χ hχ =>
  (smooth_s P hθ hθ' χ hχ).sub contDiffOn_const

include hp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A spacetime vector is the sum of its normal and its spatial part. -/
theorem time_split (X : ℝ × E) : X = (D.n p * X.1) • D.T p + ((0:ℝ),X.2) := by
  have hn := (D.positive p.1 hp p.2).ne'
  refine Prod.ext ?_ ?_
  · change X.1 = D.n p * X.1 * (D.n p)⁻¹ + 0
    rw [add_zero,mul_right_comm,mul_inv_cancel₀ hn,one_mul]
  · change X.2 = (D.n p * X.1) • (0:E) + X.2
    rw [smul_zero,zero_add]

include hθ

/-- The metric dual of a covector which vanishes on `T` is the slice dual. -/
theorem sharp_spatial {a : Lin (ℝ × E) ℝ} (ha : a (D.T p) = 0) :
    (P.jet p θ).sharp a = ((0:ℝ),raise D p (a.comp (.inr ℝ ℝ E))) := by
  refine (P.laws hp hθ).ext fun X => ?_
  rw [(P.laws hp hθ).sharp_pair]
  change a X = D.metric p ((0:ℝ),_) X
  rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add,raise_pair hp]
  conv_lhs => rw [time_split (D := D) hp X,map_add,map_smul,ha,smul_zero,zero_add]
  rfl

/-- `𝐃_TT = ∇ log n`. -/
theorem time_acceleration : (P.jet p θ).DT (P.jet p θ).T = ((0:ℝ),logGrad D p) := by
  refine (P.laws hp hθ).ext fun X => ?_
  rw [(P.laws hp hθ).acceleration]
  change _ = D.metric p ((0:ℝ),logGrad D p) X
  rw [PhaseSlab.metric_slice,mul_zero,zero_mul,zero_add,logGrad_pair hp]
  have hT : D.metric p (D.T p) X = -(D.n p * X.1) := T_pair D hp X
  change diff J P.logn p X + diff J P.logn p (D.T p) * D.metric p (D.T p) X = diff J P.logn p _
  rw [hT]
  conv_lhs => rw [time_split (D := D) hp X,map_add,map_smul]
  simp only [smul_eq_mul]
  have hX : ((D.n p * X.1) • D.T p + ((0:ℝ),X.2)).1 = X.1 :=
    (congrArg Prod.fst (time_split (D := D) hp X)).symm
  rw [hX]
  ring

/-- The spatial vectors in `Z`. -/
theorem angles_vectors (θ' : A) (Y : E) :
    (P.jet p θ).sharp ((P.jet p θ).chi ((0:ℝ),Y)) = ((0:ℝ),endo D p (chi P p θ) Y) ∧
    (P.jet p θ).sharp (P.jet p θ).zeta = ((0:ℝ),raise D p (zeta P p θ)) ∧
    (P.jet p θ).sharp ((P.jet p θ).k (P.jet p θ').N) =
      ((0:ℝ),raise D p (D.k p (PhaseSlab.normal P p θ'))) := by
  have l := P.laws hp hθ
  refine ⟨?_,?_,?_⟩
  · refine (sharp_spatial P hp hθ ?_).trans rfl
    change (P.jet p θ).chi _ (P.jet p θ).T = 0
    rw [← l.chi_proj_right,l.proj_T,map_zero]
  · refine (sharp_spatial P hp hθ ?_).trans rfl
    change (P.jet p θ).zeta (P.jet p θ).T = 0
    rw [← l.zeta_proj,l.proj_T,map_zero]
  · exact (sharp_spatial P hp hθ (l.k_T _)).trans rfl

include hθ'

/-- `Z` is the vector of the two jets. -/
theorem angles_Z : pairZ (P.jet p θ) (P.jet p θ') = ((0:ℝ),commutatorZ P p θ θ') := by
  obtain ⟨-,hq,hU,hV⟩ := angles_pair P (p := p) (θ := θ) (θ' := θ')
  obtain ⟨h₁,h₂,h₃⟩ := angles_vectors P hp hθ θ' (V P p θ θ')
  have h₄ := (angles_vectors P hp hθ' θ (U P p θ θ')).1
  have hk : (P.jet p θ).kappa ((0:ℝ),V P p θ θ') = k₁ P p θ (V P p θ θ') := by
    change (P.jet p θ).k (P.N p θ) (P.proj p θ (0,V P p θ θ')) = _
    rw [proj_slice]
    rfl
  have hj (Y : E) : (P.jet p θ').proj ((0:ℝ),Y) = ((0:ℝ),projN P p θ' Y) := proj_slice P Y
  have hs : ((0:ℝ),logGrad D p) - ((0:ℝ),raise D p (D.k p (PhaseSlab.normal P p θ'))) =
      ((0:ℝ),logGrad D p - raise D p (D.k p (PhaseSlab.normal P p θ'))) :=
    Prod.ext (sub_zero _) rfl
  rw [pairZ,hq,hU,hV,h₁,h₂,h₃,h₄,hk,time_acceleration P hp hθ,hs,hj,hj,hj]
  exact Prod.ext (by simp) rfl

/-- `𝐃_XU` for `U = L-L'-qN'`, and the differential of `q = 𝐠(L,L')`. -/
theorem angles_derivatives (X : ℝ × E) :
    diff J (fun r => q P r θ θ') p X =
      D.metric p ((P.jet p θ).DL X) (P.L p θ') + D.metric p (P.L p θ) ((P.jet p θ').DL X) ∧
    D.cov p (fun r => ((0:ℝ),U P r θ θ')) X = (P.jet p θ).DL X - (P.jet p θ').DL X -
      (diff J (fun r => q P r θ θ') p X • P.N p θ' +
        q P p θ θ' • ((P.jet p θ').DL X - (P.jet p θ').DT X)) := by
  constructor
  · refine Eq.trans ?_ (metric_rule D (P.smooth_L hθ) (P.smooth_L hθ') hp X)
    refine congrArg (fun L : Lin (ℝ × E) ℝ => L X) (diff_onSlab (fun r hr => ?_) hp)
    have hg := (pair_generators (P.laws hr hθ) (P.laws hr hθ') (angles_matched P)).2.2.1
    exact ((angles_pair P).2.1.symm.trans hg.symm)
  · have he : (fun r => ((0:ℝ),U P r θ θ')) = fun r => (1:ℝ) • P.L r θ +
        (-1:ℝ) • ((1:ℝ) • P.L r θ' + (1:ℝ) • (q P r θ θ' • P.N r θ')) := funext fun r => by
      have hN : ((0:ℝ),U P r θ θ') = P.N r θ - s P r θ θ' • P.N r θ' :=
        Prod.ext (by simp [PositivePhase.N]) rfl
      rw [hN,PositivePhase.L,PositivePhase.L,q]
      module
    have hN : SmoothVector J fun r => P.N r θ' := smooth_normal P hθ'
    have hq := smooth_smul (smooth_q P hθ hθ') hN
    have hc : SmoothVector J fun r =>
        (1:ℝ) • P.L r θ' + (1:ℝ) • (q P r θ θ' • P.N r θ') := by
      have h := smooth_sub (P.smooth_L hθ') (smooth_smul (a := fun _ : ℝ × M => (-1:ℝ))
        (fun _ _ => contDiffOn_const) hq)
      have h₀ : (fun r => P.L r θ' - (-1:ℝ) • (q P r θ θ' • P.N r θ')) = fun r =>
          (1:ℝ) • P.L r θ' + (1:ℝ) • (q P r θ θ' • P.N r θ') := funext fun r => by module
      rwa [h₀] at h
    rw [he,cov_combination hp D (P.smooth_L hθ) hc,
      cov_combination hp D (P.smooth_L hθ') hq,cov_smul hp D (smooth_q P hθ hθ') hN,
      cov_N P hp hθ']
    change (1:ℝ) • (P.jet p θ).DL X + (-1:ℝ) • ((1:ℝ) • (P.jet p θ').DL X + (1:ℝ) • _) = _
    module

/-- **Lemma `st:p1-geometry:frame`** at every point of the slab. The commutator is
`[L',U] = γ(ℓ,U)L'+Z` with `Z` in the primed screen, and `L'q` has the stated value. -/
theorem angles_frame :
    slabBracket J (fun r => P.L r θ') (fun r => ((0:ℝ),U P r θ θ')) p =
      D.slice p (logGrad D p) (U P p θ θ') • P.L p θ' + ((0:ℝ),commutatorZ P p θ θ') ∧
    D.slice p (commutatorZ P p θ θ') (PhaseSlab.normal P p θ') = 0 ∧
    transportQ P p θ θ' = -(nonaffinity P p θ + k₁ P p θ (V P p θ θ') +
      q P p θ θ' * D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ) +
      nonaffinity P p θ') * q P p θ θ' + chi P p θ (V P p θ θ') (V P p θ θ') -
      q P p θ θ' * zeta P p θ (V P p θ θ') := by
  have l := P.laws hp hθ
  have l' := P.laws hp hθ'
  have m := angles_matched P (p := p) (θ := θ) (θ' := θ')
  obtain ⟨-,hq,hU,hV⟩ := angles_pair P (p := p) (θ := θ) (θ' := θ')
  have hZ := angles_Z P hp hθ hθ'
  obtain ⟨hd,hc⟩ := angles_derivatives P hp hθ hθ' (P.L p θ')
  have hk : (P.jet p θ).kappa ((0:ℝ),V P p θ θ') = k₁ P p θ (V P p θ θ') := by
    change (P.jet p θ).k (P.N p θ) (P.proj p θ (0,V P p θ θ')) = _
    rw [proj_slice]
    rfl
  have hD : pairDq (P.jet p θ) (P.jet p θ') (P.jet p θ').L = transportQ P p θ θ' := hd.symm
  refine ⟨?_,?_,?_⟩
  · have hb := pair_bracket l l' m
    have hn : (P.jet p θ).dn ((0:ℝ),U P p θ θ') = D.slice p (logGrad D p) (U P p θ θ') :=
      (logGrad_pair hp _).symm
    rw [hU,hn,hZ] at hb
    rw [← cov_bracket D hp]
    refine Eq.trans ?_ hb
    rw [pairBracket,hD,hq,hU]
    exact congrArg (fun Y => Y - (P.jet p θ').DL ((0:ℝ),U P p θ θ')) hc
  · have hs := (pairZ_screen l l' m).2.2
    rw [hZ] at hs
    exact (metric_spatial _ _).symm.trans hs
  · have ht := pair_transport l l' m
    rw [hD,hq,hV,hk] at ht
    exact ht

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- Where the normals differ, `q < 0`. -/
theorem q_negative (hN : PhaseSlab.normal P p θ ≠ PhaseSlab.normal P p θ') :
    q P p θ θ' < 0 := by
  have h := (angle_scalars P hp hθ hθ').1
  have hg : 0 < gap P p θ θ' := Real.sqrt_pos.mpr (slice_pos D hp (sub_ne_zero.mpr hN))
  rw [h]
  nlinarith

/-- `L'q/q` where the normals differ. -/
theorem angles_quotient (hN : PhaseSlab.normal P p θ ≠ PhaseSlab.normal P p θ') :
    q P p θ θ' < 0 ∧ transportQ P p θ θ' / q P p θ θ' =
      -nonaffinity P p θ - nonaffinity P p θ' +
        chi P p θ (V P p θ θ') (V P p θ θ') / q P p θ θ' -
        (zeta P p θ (V P p θ θ') + k₁ P p θ (V P p θ θ')) -
        q P p θ θ' * D.k p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ) := by
  have hq := q_negative P hp hθ hθ' hN
  have h₀ := hq.ne
  refine ⟨hq,?_⟩
  rw [(angles_frame P hp hθ hθ').2.2]
  field_simp
  ring

end Curvature.Optical.Canonical
