import Curvature.Connection.KEvolution
import Curvature.Connection.Identities

/-!
# Second covariant derivative of the slice normal

For `st:first-optical:twisted` differentiate the normal twice on the
spacetime of an adapted frame. The commutator is the curvature on the
normal, the normal input gives the acceleration and the momentum
equation removes the spatial trace.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section
namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) (p : M)

local notation "∇" => C.metric.vectorDerivative
local notation "ν" => normal I g t

def normalBlock (a : Fin 4) : TangentSpace I p →L[ℝ] TangentSpace I p :=
  ∇ (fun q => ∇ ν q (C.e a q)) p - (∇ ν p).comp (∇ (C.e a) p)

/-- The tensor $X,Y\mapsto D^2_{X,Y}T$ in the given smooth frame. -/
def normalSecond : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  LinearMap.mk₂ ℝ (fun X Y => ∑ a, (C.frame p).repr Y a • C.normalBlock p a X)
    (fun X Y Z => by simp only [map_add,smul_add,Finset.sum_add_distrib])
    (fun c X Y => by simp only [map_smul,smul_comm _ c,Finset.smul_sum])
    (fun X Y Z => by simp only [map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib])
    (fun c X Y => by simp only [map_smul,Finsupp.smul_apply,smul_assoc,Finset.smul_sum])

theorem normalSecond_apply (X Y : TangentSpace I p) :
    C.normalSecond p X Y = ∑ a, (C.frame p).repr Y a • C.normalBlock p a X := rfl

theorem normalSecond_frame (X : TangentSpace I p) (a : Fin 4) :
    C.normalSecond p X (C.e a p) = ∇ (fun q => ∇ ν q (C.e a q)) p X - ∇ ν p (∇ (C.e a) p X) := by
  have h (b : Fin 4) : (C.frame p).repr (C.e a p) b = if a = b then 1 else 0 := by
    rw [e,Basis.repr_self,Finsupp.single_apply]
  rw [C.normalSecond_apply]
  simp only [h,ite_smul,one_smul,zero_smul,Fintype.sum_ite_eq]
  rfl

def normalCurvature : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  LinearMap.mk₂ ℝ (fun X Y => C.metric.mixed p X Y (ν p))
    (fun X Y Z => by simp [SmoothMetric.mixed])
    (fun c X Y => by simp [SmoothMetric.mixed])
    (fun X Y Z => by simp [SmoothMetric.mixed])
    (fun c X Y => by simp [SmoothMetric.mixed])

/-- The two orders differ by the curvature acting on the normal. -/
theorem normalSecond_comm (X Y : TangentSpace I p) :
    C.normalSecond p X Y - C.normalSecond p Y X = C.metric.mixed p X Y (ν p) := by
  have h : C.normalSecond p - (C.normalSecond p).flip = C.normalCurvature p := by
    refine (C.frame p).ext fun b => (C.frame p).ext fun a => ?_
    change C.normalSecond p (C.e b p) (C.e a p) - C.normalSecond p (C.e a p) (C.e b p) =
      C.metric.mixed p (C.e b p) (C.e a p) (ν p)
    have hb := C.curvature_op (X := C.e b) (Y := C.e a) (Z := C.e 0) (C.smooth b) (C.smooth a)
      (C.smooth 0) p
    have hl := C.lieBracket (C.e b) (C.e a) p
    rw [C.e_zero,← hl,bracket,map_sub] at hb
    rw [C.normalSecond_frame,C.normalSecond_frame,hb]
    abel
  exact DFunLike.congr_fun (DFunLike.congr_fun h X) Y

theorem normalSecond_normal (X : TangentSpace I p) :
    C.normalSecond p X (ν p) = ∇ C.acceleration p X - ∇ ν p (∇ ν p X) := by
  have h := C.normalSecond_frame p X 0
  rw [C.e_zero] at h
  exact h

/-- Vanishing momentum removes the spatial trace. -/
theorem normalSecond_trace (hm : C.Momentum) (l : Fin 3) :
    ∑ i : Fin 3, g p (C.normalSecond p (C.e i.succ p) (C.e i.succ p)) (C.e l.succ p) = 0 := by
  have hT := C.metric.smooth_normal C.clock C.timelike
  have hk (i m : Fin 3) (X : TangentSpace I p) : g p (∇ (C.e m.succ) p X) (C.e i.succ p) =
      C.Aform p X i.succ m.succ := by rw [C.Aform_entry,sign_succ,one_mul]
  have h₁ (i : Fin 3) : g p (∇ (fun q => ∇ ν q (C.e i.succ q)) p (C.e i.succ p)) (C.e l.succ p) =
      -D I (C.e i.succ) (C.k i l) p + ∑ m, C.r i p m l * C.k i m p := by
    have h := C.metric.pair_deriv (X := fun q => ∇ ν q (C.e i.succ q)) (Y := C.e l.succ)
      (C.metric.smooth_vectorDerivative C.atlas (C.smooth i.succ) hT)
      (C.smooth l.succ) p (C.e i.succ p)
    have he : (fun q => g q (∇ ν q (C.e i.succ q)) (C.e l.succ q)) = fun q => -C.k i l q :=
      funext fun q => (neg_neg _).symm
    rw [he,mvfderiv_fun_neg,neg_apply] at h
    have hr : g p (∇ ν p (C.e i.succ p)) (∇ (C.e l.succ) p (C.e i.succ p)) =
        -∑ m, C.r i p m l * C.k i m p := by
      rw [C.normal_expansion,map_sum,sum_apply,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul,smul_apply,smul_eq_mul,C.metric.symm,hk,neg_mul,mul_comm]
      rfl
    rw [hr] at h
    change -D I (C.e i.succ) (C.k i l) p = _ at h
    linarith
  have h₂ (i : Fin 3) : g p (∇ ν p (∇ (C.e i.succ) p (C.e i.succ p))) (C.e l.succ p) =
      -(C.k i i p * C.a l p) - ∑ m, C.r i p m i * C.k m l p := by
    rw [C.derivative_frame,Fin.sum_univ_succ,map_add,map_sum,map_smul,map_add,add_apply,
      map_smul (g p),smul_apply,smul_eq_mul,map_sum,sum_apply]
    have hz : C.Aform p (C.e i.succ p) 0 i.succ = -C.k i i p := (C.spatial_boost i i p).1
    have ha : g p (∇ ν p (C.e 0 p)) (C.e l.succ p) = C.a l p := by rw [C.e_zero]; rfl
    have hs (m : Fin 3) : g p (∇ ν p (C.Aform p (C.e i.succ p) m.succ i.succ • C.e m.succ p))
        (C.e l.succ p) = -(C.r i p m i * C.k m l p) := by
      rw [map_smul,map_smul,smul_apply,smul_eq_mul,← mul_neg]
      exact congrArg (C.r i p m i * ·) (neg_neg _).symm
    simp only [hs,Finset.sum_neg_distrib,hz,ha]
    ring
  have hm' := C.momentum_iff.mp hm p l
  rw [momentumEntry,C.beta_trace] at hm'
  simp only [C.normalSecond_frame,map_sub,sub_apply,h₁,h₂]
  have ht : ∑ i, C.k i i p * C.a l p = 0 := by rw [← Finset.sum_mul,C.trace_zero,zero_mul]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,ht]
  linarith

/-- An orthonormal frame with the same normal has the same spatial trace. -/
theorem normal_frame_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] V) {b : Basis (Fin 4) ℝ (TangentSpace I p)}
    (hb : Observer.LorentzFrame (g p).toBilinForm b 0) (h₀ : b 0 = ν p) :
    ∑ i : Fin 3, B (b i.succ) (b i.succ) = ∑ i : Fin 3, B (C.e i.succ p) (C.e i.succ p) := by
  have hg (i j : Fin 3) : g p (b i.succ) (b j.succ) = if i = j then 1 else 0 := by
    have h : g p (b i.succ) (b j.succ) =
        if i.succ = j.succ then (if i.succ = 0 then -1 else 1) else 0 := hb i.succ j.succ
    simpa only [Fin.succ_inj,Fin.succ_ne_zero,if_false] using h
  have hz (i : Fin 3) : g p (b i.succ) (C.e 0 p) = 0 := by
    have h := hb i.succ 0
    rw [if_neg (Fin.succ_ne_zero i),h₀,← C.e_zero] at h
    exact h
  have hy (j : Fin 3) : g p (C.e j.succ p) (b 0) = 0 := by
    rw [h₀,← C.e_zero,C.gram,if_neg (Fin.succ_ne_zero j)]
  have he (i : Fin 3) : b i.succ = ∑ j : Fin 3, g p (b i.succ) (C.e j.succ p) • C.e j.succ p := by
    conv_lhs => rw [C.decompose p (b i.succ),Fin.sum_univ_succ,hz]
    simp only [sign_succ,one_mul,mul_zero,zero_smul,zero_add]
  have hc (j : Fin 3) : C.e j.succ p = ∑ i : Fin 3, g p (C.e j.succ p) (b i.succ) • b i.succ := by
    have hr (i : Fin 4) : (b.repr (C.e j.succ p)) i =
        (if i = 0 then -1 else 1) * g p (C.e j.succ p) (b i) := by
      have hh : g p (C.e j.succ p) (b i) = b.repr (C.e j.succ p) i * (if i = 0 then -1 else 1) := by
        conv_lhs => rw [← b.sum_repr (C.e j.succ p)]
        have hb' (l) : g p (b l) (b i) = if l = i then (if l = 0 then -1 else 1) else 0 := hb l i
        simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hb',mul_ite,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [hh]
      split_ifs <;> ring
    conv_lhs => rw [← b.sum_repr (C.e j.succ p),Fin.sum_univ_succ,hr 0,hy]
    simp only [hr,Fin.succ_ne_zero,if_false,one_mul,mul_zero,zero_smul,zero_add]
  have ho (j l : Fin 3) : ∑ i : Fin 3, g p (b i.succ) (C.e j.succ p) * g p (b i.succ) (C.e l.succ p) =
      if j = l then 1 else 0 := by
    have h : g p (C.e j.succ p) (C.e l.succ p) = if j = l then 1 else 0 := by
      rw [C.gram,sign_succ]
      simp only [Fin.succ_inj]
    rw [← h]
    conv_rhs => rw [hc j]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [C.metric.symm p (b i.succ) (C.e j.succ p)]
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (g p (b i.succ) (C.e j.succ p) * g p (b i.succ) (C.e l.succ p)) •
          B (C.e j.succ p) (C.e l.succ p) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [he i]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_smul,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul,ho,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]

end Curvature.Connection.Setting
