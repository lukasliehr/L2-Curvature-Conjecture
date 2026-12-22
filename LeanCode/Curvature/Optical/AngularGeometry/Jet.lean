import Curvature.Geometry.MetricExtension
import Mathlib.Tactic.LinearCombination

/-!
# The optical coefficients at one point and one angle

The pointwise part of `st:fm114-1:geometry`. All coefficients of the definition are
functions of the metric, the unit normals and the first derivatives of `T`, `L`,
`log n` and `log b`. The laws record the unit relations and the two symmetric
Hessians, of the time function and of the phase. They imply every first frame row.
-/

open Set
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)

/-- The metric, frame and first covariant derivatives at a point. Here `dn` and `db`
are the differentials of `log n` and `log b`. -/
structure Jet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  g : Form V
  T : V
  N : V
  DT : V →L[ℝ] V
  DL : V →L[ℝ] V
  dn : V →L[ℝ] ℝ
  db : V →L[ℝ] ℝ

namespace Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Jet V)

def L : V := j.T + j.N
def B : V := j.T - j.N

/-- The projection `ΠX = X + g(X,T)T - g(X,N)N`. -/
def proj : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V + (j.g.flip j.T).smulRight j.T - (j.g.flip j.N).smulRight j.N

/-- The second form of the slices, `k(X,Y) = -g(D_X T,Y)`. -/
def k : Form V := -(j.g.comp j.DT)

def chi : Form V := j.g.bilinearComp (j.DL.comp j.proj) j.proj
def eta : Form V := j.k.bilinearComp j.proj j.proj
def theta : Form V := j.chi + j.eta
def gamma : Form V := j.g.bilinearComp j.proj j.proj
def kappa : V →L[ℝ] ℝ := (j.k j.N).comp j.proj
def v : V →L[ℝ] ℝ := j.dn.comp j.proj
def zeta : V →L[ℝ] ℝ := j.kappa + j.db.comp j.proj
def U : V →L[ℝ] ℝ := j.kappa - j.v
def delta : ℝ := j.k j.N j.N
def qn : ℝ := j.dn j.N
def d : ℝ := j.delta - j.qn
def nu : ℝ := j.delta + j.qn

/-- The metric dual of a covector. On a projected form it is horizontal. -/
def sharp (a : V →L[ℝ] ℝ) : V := j.g.inverse a

theorem proj_apply (X : V) : j.proj X = X + j.g X j.T • j.T - j.g X j.N • j.N := rfl
theorem k_apply (X Y : V) : j.k X Y = -j.g (j.DT X) Y := rfl
theorem chi_apply (X Y : V) : j.chi X Y = j.g (j.DL (j.proj X)) (j.proj Y) := rfl
theorem eta_apply (X Y : V) : j.eta X Y = j.k (j.proj X) (j.proj Y) := rfl
theorem gamma_apply (X Y : V) : j.gamma X Y = j.g (j.proj X) (j.proj Y) := rfl
theorem kappa_apply (X : V) : j.kappa X = j.k j.N (j.proj X) := rfl
theorem v_apply (X : V) : j.v X = j.dn (j.proj X) := rfl
theorem zeta_apply (X : V) : j.zeta X = j.kappa X + j.db (j.proj X) := rfl
theorem U_apply (X : V) : j.U X = j.kappa X - j.v X := rfl

/-- The relations satisfied by an actual optical phase. -/
structure Laws (j : Jet V) : Prop where
  symm : ∀ X Y, j.g X Y = j.g Y X
  invertible : j.g.IsInvertible
  TT : j.g j.T j.T = -1
  NN : j.g j.N j.N = 1
  TN : j.g j.T j.N = 0
  DT_T : ∀ X, j.g (j.DT X) j.T = 0
  DL_L : ∀ X, j.g (j.DL X) j.L = 0
  DL_T : ∀ X, j.g (j.DL X) j.T = j.k X j.N
  time : ∀ X Y, j.g (j.DT X) Y - j.dn X * j.g j.T Y = j.g (j.DT Y) X - j.dn Y * j.g j.T X
  optical : ∀ X Y, j.g (j.DL X) Y - j.db X * j.g j.L Y = j.g (j.DL Y) X - j.db Y * j.g j.L X

variable {j} (h : j.Laws)

namespace Laws
include h

theorem NT : j.g j.N j.T = 0 := by rw [h.symm]; exact h.TN

theorem sharp_pair (a : V →L[ℝ] ℝ) (X : V) : j.g (j.sharp a) X = a X :=
  DFunLike.congr_fun (h.invertible.self_apply_inverse a) X

theorem ext {X Y : V} (he : ∀ Z, j.g X Z = j.g Y Z) : X = Y :=
  h.invertible.injective (ContinuousLinearMap.ext he)

theorem proj_T : j.proj j.T = 0 := by
  rw [proj_apply,h.TT,h.TN]
  simp

theorem proj_N : j.proj j.N = 0 := by
  rw [proj_apply,h.NN,h.NT]
  simp

theorem proj_L : j.proj j.L = 0 := by rw [L,map_add,h.proj_T,h.proj_N,add_zero]

theorem proj_B : j.proj j.B = 0 := by rw [B,map_sub,h.proj_T,h.proj_N,sub_zero]

theorem pair_T (X : V) : j.g (j.proj X) j.T = 0 := by
  rw [proj_apply]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,h.TT,h.NT]
  ring

theorem pair_N (X : V) : j.g (j.proj X) j.N = 0 := by
  rw [proj_apply]
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul,h.NN,h.TN]
  ring

theorem T_pair (X : V) : j.g j.T (j.proj X) = 0 := by rw [h.symm]; exact h.pair_T X
theorem N_pair (X : V) : j.g j.N (j.proj X) = 0 := by rw [h.symm]; exact h.pair_N X

theorem pair_L (X : V) : j.g (j.proj X) j.L = 0 := by
  rw [L,map_add,h.pair_T,h.pair_N,add_zero]

theorem L_pair (X : V) : j.g j.L (j.proj X) = 0 := by rw [h.symm]; exact h.pair_L X

theorem proj_proj (X : V) : j.proj (j.proj X) = j.proj X := by
  rw [proj_apply (X := j.proj X),h.pair_T,h.pair_N]
  simp

omit h in
theorem proj_eq {X : V} (hT : j.g X j.T = 0) (hN : j.g X j.N = 0) : j.proj X = X := by
  rw [proj_apply,hT,hN]
  simp

omit h in
theorem split (X : V) : X = j.proj X - j.g X j.T • j.T + j.g X j.N • j.N := by
  rw [proj_apply]
  abel

theorem proj_symm (X Y : V) : j.g (j.proj X) Y = j.g X (j.proj Y) := by
  simp only [proj_apply,map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul]
  rw [h.symm j.T Y,h.symm j.N Y]
  ring

theorem proj_pair (X Y : V) : j.g (j.proj X) (j.proj Y) = j.g (j.proj X) Y := by
  rw [← h.proj_symm,h.proj_proj]

theorem gamma_eq (X Y : V) : j.gamma X Y = j.g (j.proj X) Y := h.proj_pair X Y

/-- It suffices to test with the frame and with horizontal vectors. -/
theorem ext_screen {X Y : V} (hT : j.g X j.T = j.g Y j.T) (hN : j.g X j.N = j.g Y j.N)
    (hP : ∀ Z, j.g X (j.proj Z) = j.g Y (j.proj Z)) : X = Y := by
  refine h.ext fun Z => ?_
  rw [split (j := j) Z]
  simp only [map_add,map_sub,map_smul,hT,hN,hP]

theorem LL : j.g j.L j.L = 0 := by
  simp only [L,map_add,add_apply,h.TT,h.TN,h.NT,h.NN]
  norm_num

theorem LT : j.g j.L j.T = -1 := by
  simp only [L,map_add,add_apply,h.TT,h.NT]
  norm_num

theorem LN : j.g j.L j.N = 1 := by
  simp only [L,map_add,add_apply,h.TN,h.NN]
  norm_num

theorem sharp_proj {a : V →L[ℝ] ℝ} (ha : ∀ X, a (j.proj X) = a X) :
    j.proj (j.sharp a) = j.sharp a := by
  refine h.ext fun Z => ?_
  rw [h.proj_symm,h.sharp_pair,h.sharp_pair,ha]

/-- Projection of a raised covector is the restriction of the covector. -/
theorem proj_sharp (a : V →L[ℝ] ℝ) : j.proj (j.sharp a) = j.sharp (a.comp j.proj) := by
  refine h.ext fun Z => ?_
  rw [h.proj_symm,h.sharp_pair,h.sharp_pair]
  rfl

theorem sharp_flat (X : V) : j.sharp (j.g X) = X := h.ext fun Z => h.sharp_pair _ Z

theorem chi_proj_left (X Y : V) : j.chi (j.proj X) Y = j.chi X Y := by
  rw [chi_apply,chi_apply,h.proj_proj]

theorem chi_proj_right (X Y : V) : j.chi X (j.proj Y) = j.chi X Y := by
  rw [chi_apply,chi_apply,h.proj_proj]

theorem eta_proj_left (X Y : V) : j.eta (j.proj X) Y = j.eta X Y := by
  rw [eta_apply,eta_apply,h.proj_proj]

theorem eta_proj_right (X Y : V) : j.eta X (j.proj Y) = j.eta X Y := by
  rw [eta_apply,eta_apply,h.proj_proj]

theorem kappa_proj (X : V) : j.kappa (j.proj X) = j.kappa X := by
  rw [kappa_apply,kappa_apply,h.proj_proj]

theorem v_proj (X : V) : j.v (j.proj X) = j.v X := by
  rw [v_apply,v_apply,h.proj_proj]

theorem zeta_proj (X : V) : j.zeta (j.proj X) = j.zeta X := by
  rw [zeta_apply,zeta_apply,h.proj_proj,h.kappa_proj]

theorem U_proj (X : V) : j.U (j.proj X) = j.U X := by
  rw [U_apply,U_apply,h.kappa_proj,h.v_proj]

/-! ### The time normal -/

theorem k_T (X : V) : j.k X j.T = 0 := by rw [k_apply,h.DT_T,neg_zero]

theorem k_symm {X Y : V} (hX : j.g j.T X = 0) (hY : j.g j.T Y = 0) : j.k X Y = j.k Y X := by
  have ht := h.time X Y
  rw [hX,hY] at ht
  rw [k_apply,k_apply]
  linarith

theorem acceleration (X : V) : j.g (j.DT j.T) X = j.dn X + j.dn j.T * j.g j.T X := by
  have ht := h.time X j.T
  rw [h.DT_T,h.TT] at ht
  linarith

theorem eta_symm (X Y : V) : j.eta X Y = j.eta Y X := h.k_symm (h.T_pair X) (h.T_pair Y)

theorem k_N (X : V) : j.k (j.proj X) j.N = j.kappa X := by
  rw [h.k_symm (h.T_pair X) h.TN]
  rfl

/-! ### The generator -/

theorem generator : j.DL j.L = -j.d • j.L ∧ j.db j.L = -j.d := by
  have hs (X : V) : j.g (j.DL j.L) X = j.db j.L * j.g j.L X := by
    have hh := h.optical j.L X
    rw [h.DL_L,h.LL] at hh
    linarith
  have hd : j.k j.L j.N = j.d := by
    have ha := h.acceleration j.N
    rw [h.TN] at ha
    rw [L,map_add,add_apply,k_apply j j.T,ha,d,delta,qn]
    ring
  have hb : j.db j.L = -j.d := by
    have hh := hs j.T
    rw [h.DL_T,hd,h.LT] at hh
    linarith
  exact ⟨h.ext fun X => by rw [hs,hb,map_smul,smul_apply,smul_eq_mul],hb⟩

theorem chi_symm (X Y : V) : j.chi X Y = j.chi Y X := by
  have hh := h.optical (j.proj X) (j.proj Y)
  rw [h.L_pair,h.L_pair] at hh
  rw [chi_apply,chi_apply]
  linarith

/-- The horizontal row `D_X L = χ(X,·)♯ - κ(X)L`. -/
theorem horizontal (X : V) : j.DL (j.proj X) = j.sharp (j.chi X) - j.kappa X • j.L := by
  have ht : j.g (j.DL (j.proj X)) j.T = j.kappa X := by rw [h.DL_T,h.k_N]
  have hn : j.g (j.DL (j.proj X)) j.N = -j.kappa X := by
    have hh := h.DL_L (j.proj X)
    rw [L,map_add,ht] at hh
    linarith
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [ht,map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.LT,← h.chi_proj_right,h.proj_T]
    simp
  · rw [hn,map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.LN,← h.chi_proj_right,h.proj_N]
    simp
  · rw [map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.L_pair,h.chi_proj_right,chi_apply]
    simp

/-- The time row `D_T L = q_n L + ζ♯`. -/
theorem along_T : j.DL j.T = j.qn • j.L + j.sharp j.zeta := by
  have hz (X : V) : j.zeta (j.proj X) = j.zeta X := h.zeta_proj X
  have ht : j.g (j.DL j.T) j.T = -j.qn := by
    rw [h.DL_T,k_apply,h.acceleration,h.TN,qn]
    ring
  have hn : j.g (j.DL j.T) j.N = j.qn := by
    have hh := h.DL_L j.T
    rw [L,map_add,ht] at hh
    linarith
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [ht,map_add,map_smul,add_apply,smul_apply,h.sharp_pair,h.LT,← hz,h.proj_T]
    simp
  · rw [hn,map_add,map_smul,add_apply,smul_apply,h.sharp_pair,h.LN,← hz,h.proj_N]
    simp
  · rw [map_add,map_smul,add_apply,smul_apply,h.sharp_pair,h.L_pair,hz]
    have hh := h.optical j.T (j.proj Z)
    rw [h.L_pair,h.LT,h.DL_T,h.k_N] at hh
    rw [zeta_apply,smul_zero,zero_add]
    linarith

/-- The normal row `D_N L = -δL - ζ♯`. -/
theorem along_N : j.DL j.N = -j.delta • j.L - j.sharp j.zeta := by
  have hN : j.N = j.L - j.T := by simp [L]
  rw [hN,map_sub,h.generator.1,h.along_T,d]
  module

/-- The incoming row `D_B L = νL + 2ζ♯`. -/
theorem incoming : j.DL j.B = j.nu • j.L + (2:ℝ) • j.sharp j.zeta := by
  rw [B,map_sub,h.along_T,h.along_N,nu]
  module

/-- The outgoing derivative of the time normal, `D_L T = -dN - U♯`. -/
theorem time_along : j.DT j.L = -j.d • j.N - j.sharp j.U := by
  have hs (X : V) : j.g (j.DT j.L) X = j.dn X + j.dn j.T * j.g j.T X - j.k j.N X := by
    rw [L,map_add,map_add,add_apply,h.acceleration,k_apply]
    ring
  refine h.ext_screen ?_ ?_ fun Z => ?_
  · rw [h.DT_T,map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.NT,← h.U_proj,h.proj_T]
    simp
  · rw [hs,map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.NN,← h.U_proj,h.proj_N,h.TN,
      map_zero,smul_eq_mul,d,delta,qn]
    ring
  · rw [hs,map_sub,map_smul,sub_apply,smul_apply,h.sharp_pair,h.N_pair,h.T_pair,h.U_proj,
      U_apply,kappa_apply,v_apply,smul_zero]
    ring

/-- The outgoing derivative of the spatial normal, `D_L N = U♯ - dT`. -/
theorem normal_along : j.DL j.L - j.DT j.L = j.sharp j.U - j.d • j.T := by
  rw [h.generator.1,h.time_along,L]
  module

end Laws
end Jet
end Curvature.Optical.AngularGeometry
