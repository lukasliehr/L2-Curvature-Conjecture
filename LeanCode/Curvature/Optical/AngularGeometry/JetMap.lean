import Curvature.Optical.AngularGeometry.Jet

/-!
# Optical coefficients under a linear isometry

For the derived fields of `st:fm114-1:geometry`. All coefficients are algebraic in the first
order data at a point. If the data correspond under a linear map of the tangent spaces, for
instance the differential of a chart, then every coefficient corresponds as a scalar, a vector
or a form.
-/

noncomputable section

namespace Curvature.Optical.AngularGeometry.Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first order data `j` and `j'` correspond under the linear map `A`. -/
structure Related (A : V →L[ℝ] V) (j j' : Jet V) : Prop where
  g : ∀ X Y, j.g X Y = j'.g (A X) (A Y)
  T : A j.T = j'.T
  N : A j.N = j'.N
  DT : ∀ X, A (j.DT X) = j'.DT (A X)
  DL : ∀ X, A (j.DL X) = j'.DL (A X)
  dn : ∀ X, j.dn X = j'.dn (A X)
  db : ∀ X, j.db X = j'.db (A X)

namespace Related

variable {A : V →L[ℝ] V} {j j' : Jet V} (h : Related A j j')
include h

theorem L : A j.L = j'.L := by rw [Jet.L,map_add,h.T,h.N]; rfl
theorem B : A j.B = j'.B := by rw [Jet.B,map_sub,h.T,h.N]; rfl

theorem proj (X : V) : A (j.proj X) = j'.proj (A X) := by
  rw [proj_apply,proj_apply,map_sub,map_add,map_smul,map_smul,h.g,h.g,h.T,h.N]

theorem k (X Y : V) : j.k X Y = j'.k (A X) (A Y) := by rw [k_apply,k_apply,h.g,h.DT]

theorem chi (X Y : V) : j.chi X Y = j'.chi (A X) (A Y) := by
  rw [chi_apply,chi_apply,h.g,h.DL,h.proj,h.proj]

theorem eta (X Y : V) : j.eta X Y = j'.eta (A X) (A Y) := by
  rw [eta_apply,eta_apply,h.k,h.proj,h.proj]

theorem theta (X Y : V) : j.theta X Y = j'.theta (A X) (A Y) :=
  congrArg₂ (· + ·) (h.chi X Y) (h.eta X Y)

theorem gamma (X Y : V) : j.gamma X Y = j'.gamma (A X) (A Y) := by
  rw [gamma_apply,gamma_apply,h.g,h.proj,h.proj]

theorem kappa (X : V) : j.kappa X = j'.kappa (A X) := by
  rw [kappa_apply,kappa_apply,h.k,h.proj,h.N]

theorem v (X : V) : j.v X = j'.v (A X) := by rw [v_apply,v_apply,h.dn,h.proj]

theorem zeta (X : V) : j.zeta X = j'.zeta (A X) := by
  rw [zeta_apply,zeta_apply,h.kappa,h.db,h.proj]

theorem U (X : V) : j.U X = j'.U (A X) := by rw [U_apply,U_apply,h.kappa,h.v]

theorem delta : j.delta = j'.delta := by rw [Jet.delta,Jet.delta,h.k,h.N]
theorem qn : j.qn = j'.qn := by rw [Jet.qn,Jet.qn,h.dn,h.N]
theorem d : j.d = j'.d := by rw [Jet.d,Jet.d,h.delta,h.qn]
theorem nu : j.nu = j'.nu := by rw [Jet.nu,Jet.nu,h.delta,h.qn]

/-- The dual vectors of corresponding covectors correspond. -/
theorem sharp (hj : j.Laws) (hj' : j'.Laws) (hA : Function.Surjective A) {a a' : V →L[ℝ] ℝ}
    (ha : ∀ X, a X = a' (A X)) : A (j.sharp a) = j'.sharp a' := by
  refine hj'.ext fun Z => ?_
  obtain ⟨X,rfl⟩ := hA Z
  rw [← h.g,hj.sharp_pair,hj'.sharp_pair,ha]

end Related

/-- Data that correspond under the identity are equal. -/
theorem Related.eq {j j' : Jet V} (h : Related (.id ℝ V) j j') : j = j' := by
  obtain ⟨g,T,N,DT,DL,dn,db⟩ := j
  obtain ⟨g',T',N',DT',DL',dn',db'⟩ := j'
  obtain ⟨hg,hT,hN,hDT,hDL,hdn,hdb⟩ := h
  congr 1
  · exact ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => hg X Y
  · exact ContinuousLinearMap.ext hDT
  · exact ContinuousLinearMap.ext hDL
  · exact ContinuousLinearMap.ext hdn
  · exact ContinuousLinearMap.ext hdb

end Curvature.Optical.AngularGeometry.Jet
