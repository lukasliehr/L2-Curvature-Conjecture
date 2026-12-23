import Curvature.Optical.AngularGeometry.Jet

/-!
# The algebra of two optical phases at one point

Preparation for `st:p1-geometry:frame`. The first order data of two phases at one point are two
jets with a common metric, time normal and lapse. With `U = L-L'-qN'` and vanishing torsion the
commutator `[L',U]` is a combination of covariant derivatives, and `q = g(L,L')` is differentiated
by metric compatibility. The frame identities of the two jets turn both into linear identities.
-/

noncomputable section

namespace Curvature.Optical.HessianProjection.Second

open AngularGeometry (Jet)
open AngularGeometry.Jet

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Two phases at one point have the same metric, time normal and lapse. -/
structure Matched (j j' : Jet W) : Prop where
  g : j'.g = j.g
  T : j'.T = j.T
  DT : j'.DT = j.DT
  dn : j'.dn = j.dn

section Fields

variable (j j' : Jet W)

/-- `s = g(N,N')`. -/
def pairS : ℝ := j.g j.N j'.N

/-- `q = s-1`. -/
def pairQ : ℝ := pairS j j' - 1

/-- `U = N-sN'`. -/
def pairU : W := j.N - pairS j j' • j'.N

/-- `V = N'-sN`. -/
def pairV : W := j'.N - pairS j j' • j.N

/-- The derivative of `q = g(L,L')` by metric compatibility. -/
def pairDq (X : W) : ℝ := j.g (j.DL X) j'.L + j.g j.L (j'.DL X)

/-- `D_{L'}U - D_UL'` for `U = L-L'-qN'`, where `N' = L'-T`. -/
def pairBracket : W := j.DL j'.L - j'.DL j'.L - (pairDq j j' j'.L • j'.N +
  pairQ j j' • (j'.DL j'.L - j'.DT j'.L)) - j'.DL (pairU j j')

/-- The spatial part `Z` of the commutator, with `ℓ = D_TT`. -/
def pairZ : W := -(j.d • pairU j j') + j'.proj (j.sharp (j.chi (pairV j j'))) -
  j'.sharp (j'.chi (pairU j j')) - j.kappa (pairV j j') • pairU j j' -
  pairQ j j' • j'.proj (j.sharp j.zeta) - (pairQ j j' * j.k j.N j.N) • pairU j j' +
  pairQ j j' • j'.proj (j.DT j.T - j.sharp (j.k j'.N))

end Fields

variable {j j' : Jet W} (h : j.Laws) (h' : j'.Laws) (m : Matched j j')
include h h' m

/-- The products of the normals. -/
theorem pair_products : j.g j'.N j'.N = 1 ∧ j.g j.T j'.N = 0 ∧ j.g j'.N j.T = 0 ∧
    j.g j'.N j.N = pairS j j' := by
  have h₁ := h'.NN
  have h₂ := h'.TN
  have h₃ := h'.NT
  rw [m.g] at h₁
  rw [m.g,m.T] at h₂ h₃
  exact ⟨h₁,h₂,h₃,h.symm _ _⟩

/-- `U` lies in the primed screen and `V` in the unprimed one. -/
theorem pair_screens : j'.proj (pairU j j') = pairU j j' ∧ j.proj (pairV j j') = pairV j j' ∧
    j.proj j'.N = pairV j j' ∧ j.g (pairU j j') j.T = 0 ∧ j.g (pairU j j') j'.N = 0 ∧
    j.g (pairV j j') j.T = 0 ∧ j.g (pairV j j') j.N = 0 := by
  obtain ⟨hN,hT,hT',hs⟩ := pair_products h h' m
  have h₀ : j.g j.N j'.N = pairS j j' := rfl
  have hU : j.g (pairU j j') j.T = 0 := by
    rw [pairU,map_sub,map_smul,sub_apply,smul_apply,h.NT,hT',smul_zero,sub_zero]
  have hU' : j.g (pairU j j') j'.N = 0 := by
    rw [pairU,map_sub,map_smul,sub_apply,smul_apply,hN,h₀,smul_eq_mul,mul_one,sub_self]
  have hV : j.g (pairV j j') j.T = 0 := by
    rw [pairV,map_sub,map_smul,sub_apply,smul_apply,h.NT,hT',smul_zero,sub_zero]
  have hV' : j.g (pairV j j') j.N = 0 := by
    rw [pairV,map_sub,map_smul,sub_apply,smul_apply,h.NN,hs,smul_eq_mul,mul_one,sub_self]
  refine ⟨Laws.proj_eq (by rw [m.g,m.T]; exact hU) (by rw [m.g]; exact hU'),
    Laws.proj_eq hV hV',?_,hU,hU',hV,hV'⟩
  rw [proj_apply,hT',hs,zero_smul,add_zero,pairV]

/-- The generators differ by `L' = L+V+qN` and `L = L'+U+qN'`. -/
theorem pair_generators : j'.L = j.L + pairV j j' + pairQ j j' • j.N ∧
    j.L = j'.L + pairU j j' + pairQ j j' • j'.N ∧ j.g j.L j'.L = pairQ j j' ∧
    j.proj j'.L = pairV j j' := by
  obtain ⟨-,hT,-,-⟩ := pair_products h h' m
  have h₀ : j.g j.N j'.N = pairS j j' := rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [Jet.L,Jet.L,m.T,pairV,pairQ]
    module
  · rw [Jet.L,Jet.L,m.T,pairU,pairQ]
    module
  · rw [Jet.L,Jet.L,m.T]
    simp only [map_add,add_apply,h.TT,h.NT,hT,h₀,pairQ]
    ring
  · rw [Jet.L,m.T,map_add,h.proj_T,zero_add]
    exact (pair_screens h h' m).2.2.1

/-- `D_{L'}L = -(d+k₁(V)+qk(N,N))L+χ♯(V)-qζ♯`. -/
theorem pair_derivative : j.DL j'.L =
    -(j.d + j.kappa (pairV j j') + pairQ j j' * j.k j.N j.N) • j.L +
      j.sharp (j.chi (pairV j j')) - pairQ j j' • j.sharp j.zeta := by
  have h₁ := h.horizontal (pairV j j')
  rw [(pair_screens h h' m).2.1] at h₁
  have h₂ := h.along_N
  rw [delta] at h₂
  rw [(pair_generators h h' m).1,map_add,map_add,map_smul,h.generator.1,h₁,h₂]
  module

/-- The covectors `χ(V,·)` and `ζ` at `L'` and `N'`. -/
theorem pair_values : j.chi (pairV j j') j'.L = j.chi (pairV j j') (pairV j j') ∧
    j.chi (pairV j j') j'.N = j.chi (pairV j j') (pairV j j') ∧
    j.chi (pairV j j') j.T = 0 ∧ j.zeta j'.L = j.zeta (pairV j j') ∧
    j.zeta j'.N = j.zeta (pairV j j') ∧ j.zeta j.T = 0 := by
  have hL := (pair_generators h h' m).2.2.2
  have hN := (pair_screens h h' m).2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← h.chi_proj_right _ j'.L,hL]
  · rw [← h.chi_proj_right _ j'.N,hN]
  · rw [← h.chi_proj_right,h.proj_T,map_zero]
  · rw [← h.zeta_proj j'.L,hL]
  · rw [← h.zeta_proj j'.N,hN]
  · rw [← h.zeta_proj,h.proj_T,map_zero]

/-- `L'q = -(d+k₁(V)+qk(N,N)+d')q+χ(V,V)-qζ(V)`. -/
theorem pair_transport : pairDq j j' j'.L =
    -(j.d + j.kappa (pairV j j') + pairQ j j' * j.k j.N j.N + j'.d) * pairQ j j' +
      j.chi (pairV j j') (pairV j j') - pairQ j j' * j.zeta (pairV j j') := by
  obtain ⟨h₁,-,-,h₂,-,-⟩ := pair_values h h' m
  have hq := (pair_generators h h' m).2.2.1
  rw [pairDq,pair_derivative h h' m,h'.generator.1]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,h.sharp_pair,
    h₁,h₂,hq]
  ring

/-- `L'q/q` where the normals differ. -/
theorem pair_quotient (hq : pairQ j j' ≠ 0) : pairDq j j' j'.L / pairQ j j' =
    -j.d - j'.d + j.chi (pairV j j') (pairV j j') / pairQ j j' -
      (j.zeta (pairV j j') + j.kappa (pairV j j')) - pairQ j j' * j.k j.N j.N := by
  rw [pair_transport h h' m]
  field_simp
  ring

/-- The coefficient of `L'` in the commutator is the lapse derivative along `U`. -/
theorem pair_lapse : j.dn (pairU j j') = -j.d - j.kappa (pairV j j') -
    pairQ j j' * j.k j.N j.N + pairS j j' * j'.d + j'.kappa (pairU j j') := by
  obtain ⟨-,hT,-,-⟩ := pair_products h h' m
  obtain ⟨hU,hV,-⟩ := pair_screens h h' m
  have hk : j'.k = j.k := by rw [Jet.k,Jet.k,m.g,m.DT]
  have hs : j.k j'.N j.N = j.k j.N j'.N := h.k_symm hT h.TN
  have h₁ : j.kappa (pairV j j') = j.k j.N j'.N - pairS j j' * j.k j.N j.N := by
    rw [kappa_apply,hV,pairV,map_sub,map_smul,smul_eq_mul]
  have h₂ : j'.kappa (pairU j j') = j.k j.N j'.N - pairS j j' * j.k j'.N j'.N := by
    rw [kappa_apply,hU,hk,pairU,map_sub,map_smul,smul_eq_mul,hs]
  have h₃ : j'.d = j.k j'.N j'.N - j.dn j'.N := by rw [d,delta,qn,hk,m.dn]
  have h₄ : j.d = j.k j.N j.N - j.dn j.N := rfl
  rw [h₁,h₂,h₃,h₄,pairU,map_sub,map_smul,smul_eq_mul,pairQ]
  ring

/-- `Π'(D_{L'}N') = -Π'(ℓ-k(N',·)♯)`, with `ℓ = D_TT`. -/
theorem pair_time : j'.sharp j'.U = -j'.proj (j.DT j.T - j.sharp (j.k j'.N)) := by
  have hk : j'.k = j.k := by rw [Jet.k,Jet.k,m.g,m.DT]
  have hsh (a : W →L[ℝ] ℝ) : j'.sharp a = j.sharp a := by rw [sharp,sharp,m.g]
  have ha : j.DT j.T = j.sharp j.dn + j.dn j.T • j.T := h.ext fun X => by
    rw [h.acceleration,map_add,map_smul,add_apply,smul_apply,h.sharp_pair,smul_eq_mul]
  have hT : j'.proj j.T = 0 := by rw [← m.T]; exact h'.proj_T
  have hU : j'.sharp j'.U = j'.proj (j.sharp (j.k j'.N)) - j'.proj (j.sharp j.dn) := by
    have h₁ : j'.U = (j.k j'.N).comp j'.proj - j.dn.comp j'.proj := by
      rw [Jet.U,Jet.kappa,Jet.v,hk,m.dn]
    have h₂ := h'.proj_sharp (j.k j'.N)
    have h₃ := h'.proj_sharp j.dn
    rw [hsh] at h₂ h₃
    rw [h₂,h₃,h₁]
    exact map_sub _ _ _
  rw [hU,ha,map_sub,map_add,map_smul,hT,smul_zero,add_zero,neg_sub]

/-- The commutator is `g(ℓ,U)L'+Z`. -/
theorem pair_bracket : pairBracket j j' = j.dn (pairU j j') • j'.L + pairZ j j' := by
  obtain ⟨-,h₁,h₀,-,h₂,h₃⟩ := pair_values h h' m
  have hL := (pair_generators h h' m).2.1
  have hP (A : W) : A = j'.proj A - j.g A j.T • j.T + j.g A j'.N • j'.N := by
    have hs := Laws.split (j := j') A
    rwa [m.g,m.T] at hs
  have hA := hP (j.sharp (j.chi (pairV j j')))
  have hB := hP (j.sharp j.zeta)
  rw [h.sharp_pair,h.sharp_pair,h₀,h₁,zero_smul,sub_zero] at hA
  rw [h.sharp_pair,h.sharp_pair,h₂,h₃,zero_smul,sub_zero] at hB
  have hN := h'.normal_along
  rw [pair_time h h' m] at hN
  have hH := h'.horizontal (pairU j j')
  rw [(pair_screens h h' m).1] at hH
  have hT : j'.T = j'.L - j'.N := by rw [Jet.L,add_sub_cancel_right]
  have hl := pair_lapse h h' m
  have hq : pairS j j' = pairQ j j' + 1 := by rw [pairQ]; ring
  rw [hq] at hl
  rw [pairBracket,pairZ,hN,hH,h'.generator.1,pair_derivative h h' m,pair_transport h h' m,hT,hl]
  linear_combination (norm := module) hA - pairQ j j' • hB -
    (j.d + j.kappa (pairV j j') + pairQ j j' * j.k j.N j.N) • hL

/-- `Z` is spatial and orthogonal to `N'`. -/
theorem pairZ_screen : j'.proj (pairZ j j') = pairZ j j' ∧ j.g (pairZ j j') j.T = 0 ∧
    j.g (pairZ j j') j'.N = 0 := by
  have hs : j'.proj (j'.sharp (j'.chi (pairU j j'))) = j'.sharp (j'.chi (pairU j j')) :=
    h'.sharp_proj fun X => h'.chi_proj_right _ X
  have he : j'.proj (pairZ j j') = pairZ j j' := by
    rw [pairZ]
    simp only [map_add,map_sub,map_neg,map_smul,h'.proj_proj,(pair_screens h h' m).1,hs]
  refine ⟨he,?_,?_⟩
  · rw [← he,← m.g,← m.T]
    exact h'.pair_T _
  · rw [← he,← m.g]
    exact h'.pair_N _

end Curvature.Optical.HessianProjection.Second
