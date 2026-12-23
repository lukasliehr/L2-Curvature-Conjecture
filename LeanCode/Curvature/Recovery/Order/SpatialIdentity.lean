import Curvature.Recovery.Order.LeafIdentity
import Curvature.Recovery.Setting.Potential

/-!
# The exact spatial source on a Coulomb leaf

The pointwise identities of `st:a25-spatial-recovery:identity`, evaluated from the algebra of a
leaf. The potential is only a smooth triple of matrices on the leaf. The connection, the curvature
and the bracket coefficients are restrictions of fields on the slab.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Recovery.SpatialSource

open Connection (D Level Mat Setting comm ev ev_ext evm evm_lie evm_smul matrix operatorComm
  smoothAlgebra)
open Connection.Words (leafAlgebra leaf_commutator ev_lap lap_val ofFrame ofFrame_lap)
open WeylArray (epsilon)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The trace `𝒟 = ∑ e_j A_j`. -/
def traceField (p : M) : Mat := ∑ j : Fin 3, matrix (D I (C.e j.succ)) (C.A j.succ) p

/-- The tensor `H_ji = F_ji + c_ji^h A_h - [A_j,A_i]`. -/
def curlField (j i : Fin 3) (p : M) : Mat := C.F j.succ i.succ p +
  ∑ h : Fin 3, C.bracketEntry j i h p • C.A h.succ p - comm (C.A j.succ p) (C.A i.succ p)

/-- The coefficient `Q_q^h` of the first derivatives in `[Δ,e_q]`. -/
def firstField (q h : Fin 3) (p : M) : ℝ := ∑ j, D I (C.e j.succ) (fun z => C.r j z h q) p -
  ∑ j : Fin 3, C.F j.succ q.succ p h.succ j.succ - ∑ j, ∑ v, C.bracketEntry j q v p * C.r v p h j +
    ∑ j : Fin 3, comm (C.A j.succ p) (C.A q.succ p) h.succ j.succ +
      ∑ j, C.beta j p * C.bracketEntry q j h p

/-! ### Values of the algebraic expressions -/

section Values

variable (p : M)

theorem ev_coefficient (j i h : Fin 3) :
    ev I p (coefficient C.algebra j i h) = C.bracketEntry j i h p := by
  rw [coefficient,map_sub,C.ev_r,C.ev_r]
  rfl

theorem val_coefficient (j i h : Fin 3) :
    (coefficient C.algebra j i h).1 = C.bracketEntry j i h :=
  funext fun p => ev_coefficient C p j i h

theorem val_beta (h : Fin 3) : (C.algebra.β h).1 = C.beta h := funext fun p => C.ev_β p h

theorem evm_trace : evm I p (trace C.algebra) = traceField C p := by
  simp only [trace,map_sum,C.evm_d,C.evm_A,traceField]

theorem evm_curlForm (j i : Fin 3) : evm I p (curlForm C.algebra j i) = curlField C j i p := by
  simp only [curlForm,map_sub,map_add,map_sum,evm_smul,C.evm_F,C.evm_A,Setting.evm_comm,
    ev_coefficient,curlField]

theorem ev_firstEntry (q h : Fin 3) :
    ev I p (firstEntry C.algebra q h) = firstField C q h p := by
  have hF (j : Fin 3) : ev I p (C.algebra.F j.succ q.succ h.succ j.succ) =
      C.F j.succ q.succ p h.succ j.succ :=
    congrArg (fun U : Mat => U h.succ j.succ) (C.evm_F (p := p) j.succ q.succ)
  have hA (j : Fin 3) : ev I p (⁅C.algebra.A j.succ,C.algebra.A q.succ⁆ h.succ j.succ) =
      comm (C.A j.succ p) (C.A q.succ p) h.succ j.succ := by
    have h := Setting.evm_comm (p := p) (C.algebra.A j.succ) (C.algebra.A q.succ)
    rw [C.evm_A,C.evm_A] at h
    exact congrArg (fun U : Mat => U _ _) h
  simp only [firstEntry,map_add,map_sub,map_sum,map_mul,hF,hA,ev_coefficient,C.ev_β,C.ev_r,C.ev_d,
    firstField]
  rfl

end Values

/-! ### Identities on the slab -/

section Slab

variable (p : M)

theorem trace_field_space (hc : C.Coulomb) (a b : Fin 3) :
    traceField C p a.succ b.succ = ∑ j, C.beta j p * C.r j p a b := by
  have h := congrArg (ev I p) (trace_space C.algebra (C.algebra_coulomb hc) a b)
  simp only [map_sum,map_mul,C.ev_β,C.ev_r] at h
  rw [← evm_trace]
  exact h

theorem trace_field_boost (hv : C.metric.Vacuum) (b : Fin 3) :
    traceField C p 0 b.succ =
        -(∑ j, C.beta j p * C.k j b p) - ∑ j, ∑ i, C.r j p i b * C.k j i p ∧
      traceField C p b.succ 0 =
        -(∑ j, C.beta j p * C.k j b p) - ∑ j, ∑ i, C.r j p i b * C.k j i p := by
  have h := trace_boost C.algebra (C.algebra_vacuum hv).momentum b
  rw [← evm_trace]
  constructor
  · have h := congrArg (ev I p) h.1
    simp only [map_sub,map_neg,map_sum,map_mul,C.ev_β,C.ev_r,C.ev_k] at h
    exact h
  · have h := congrArg (ev I p) h.2
    simp only [map_sub,map_neg,map_sum,map_mul,C.ev_β,C.ev_r,C.ev_k] at h
    exact h

theorem trace_field_zero : traceField C p 0 0 = 0 := by
  rw [← evm_trace]
  exact (congrArg (ev I p) (trace_zero C.algebra)).trans (map_zero _)

/-- The equation for `ΔA_i` in the frame. -/
theorem laplacian_connection (i : Fin 3) : matrix C.lap (C.A i.succ) p =
    ∑ j : Fin 3, matrix (D I (C.e j.succ)) (curlField C j i) p +
      matrix (D I (C.e i.succ)) (traceField C) p +
      ∑ j : Fin 3, ∑ h : Fin 3, C.bracketEntry j i h p •
        matrix (D I (C.e h.succ)) (C.A j.succ) p -
      ∑ j : Fin 3, C.beta j p • matrix (D I (C.e j.succ)) (C.A i.succ) p := by
  have h : C.algebra.lapM (C.algebra.A i.succ) =
      ∑ j : Fin 3, Connection.matD (C.algebra.d j) (curlForm C.algebra j i) +
        Connection.matD (C.algebra.d i) (trace C.algebra) +
        ∑ j : Fin 3, ∑ h : Fin 3, coefficient C.algebra j i h •
          Connection.matD (C.algebra.d h) (C.algebra.A j.succ) -
        ∑ j : Fin 3, C.algebra.β j • Connection.matD (C.algebra.d j) (C.algebra.A i.succ) := by
    ext u v : 1
    rw [C.algebra.lapM_apply,← ofFrame_lap]
    refine (lap_first (ofFrame C.algebra) (fun j => C.algebra.A j.succ u v) i).trans ?_
    simp only [curlForm_eq,trace,Matrix.sub_apply,Matrix.add_apply,Matrix.sum_apply,
      Matrix.smul_apply,Connection.matD_apply,smul_eq_mul]
    rfl
  have h := congrArg (evm I p) h
  simpa only [map_sub,map_add,map_sum,evm_smul,C.evm_lapM,C.evm_d,C.evm_A,evm_curlForm,evm_trace,
    ev_coefficient,C.ev_β] using h

end Slab

/-! ### Identities on a leaf -/

section Leaf

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j)
include L

/-- A frame derivative along the leaf of a restricted field. -/
theorem leaf_derivative (f : smoothAlgebra I M) (i : Fin 3) (x : N) :
    D J (C.leafE J j i) (fun y => f.1 (j y)) x = D I (C.e i.succ) f.1 (j x) :=
  C.leaf_directional L f.2 i x

/-- The commutator `U_q f = [Δ,e_q] f`. -/
theorem commutator_first {f : N → ℝ} (hf : SmoothScalar J f) (q : Fin 3) (x : N) :
    operatorComm (C.laplacian L) (D J (C.leafE J j q)) f x =
      ∑ l, ∑ h, C.bracketEntry l q h (j x) *
          (D J (C.leafE J j l) (D J (C.leafE J j h) f) x +
            D J (C.leafE J j h) (D J (C.leafE J j l) f) x) +
        ∑ h, firstField C q h (j x) * D J (C.leafE J j h) f x := by
  have hc (l h : Fin 3) : D J (C.leafE J j l) (fun y => C.bracketEntry l q h (j y)) x =
      ev I (j x) (C.algebra.d l (coefficient C.algebra l q h)) := by
    rw [← val_coefficient]
    exact leaf_derivative C L _ l x
  have hb (h : Fin 3) : D J (C.leafE J j q) (fun y => C.beta h (j y)) x =
      ev I (j x) (C.algebra.d q (C.algebra.β h)) := by
    rw [← val_beta]
    exact leaf_derivative C L _ q x
  have hq (h : Fin 3) : firstField C q h (j x) =
      ∑ l, ev I (j x) (C.algebra.d l (coefficient C.algebra l q h)) +
        ev I (j x) (C.algebra.d q (C.algebra.β h)) +
        ∑ l, C.beta l (j x) * C.bracketEntry q l h (j x) := by
    rw [← ev_firstEntry,← firstEntry_eq]
    simp only [map_add,map_sum,map_mul,C.ev_β,ev_coefficient]
  rw [leaf_commutator C L hf]
  simp only [hc,hb,hq,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun h l => ev I (j x) (C.algebra.d l (coefficient C.algebra l q h)) *
      D J (C.leafE J j h) f x),
    Finset.sum_comm (f := fun h l => C.beta l (j x) * C.bracketEntry q l h (j x) *
      D J (C.leafE J j h) f x)]
  ring

/-- The equation for `ΔE_0`, with `E_0 = A - curl B` for a potential on the leaf. -/
theorem laplacian_error {B : Fin 3 → N → Mat} (hB : ∀ l u v, SmoothScalar J fun x => B l x u v)
    (he : ∀ l u v x, -C.laplacian L (fun y => B l y u v) x = curlA C l (j x) u v) (i : Fin 3)
    (u v : Fin 4) (x : N) :
    C.laplacian L (fun y => C.A i.succ (j y) u v -
        ∑ p, ∑ l, epsilon i p l * D J (C.leafE J j p) (fun z => B l z u v) y) x =
      matrix (D I (C.e i.succ)) (traceField C) (j x) u v +
        ∑ m : Fin 3, ∑ h : Fin 3, C.bracketEntry m i h (j x) *
          matrix (D I (C.e h.succ)) (C.A m.succ) (j x) u v -
        ∑ m : Fin 3, C.beta m (j x) * matrix (D I (C.e m.succ)) (C.A i.succ) (j x) u v -
        ∑ p, ∑ l, epsilon i p l *
          operatorComm (C.laplacian L) (D J (C.leafE J j p)) (fun y => B l y u v) x := by
  let a (m : Fin 3) : smoothAlgebra J N :=
    ⟨fun y => C.A m.succ (j y) u v,(C.smooth_A m.succ u v).comp L.extension⟩
  let b (l : Fin 3) : smoothAlgebra J N := ⟨fun y => B l y u v,hB l u v⟩
  have ha (m h : Fin 3) (y : N) : D J (C.leafE J j h) (a m).1 y =
      matrix (D I (C.e h.succ)) (C.A m.succ) (j y) u v :=
    leaf_derivative C L ⟨fun p => C.A m.succ p u v,C.smooth_A m.succ u v⟩ h y
  have hl (l : Fin 3) : (leafAlgebra C L).lap (b l) = -leafCurl (leafAlgebra C L) a l :=
    ev_ext fun y => by
      rw [ev_lap,map_neg,← neg_eq_iff_eq_neg]
      refine (he l u v y).trans ((congrFun (congrFun (matrices_curlA C) (j y)) (l,u,v)).trans ?_)
      simp only [leafCurl,map_sum,map_smul,smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        congrArg (epsilon l p q * ·) (ha q p y).symm
  have hs : ∑ m, (leafAlgebra C L).e m (a m) =
      ⟨fun y => (trace C.algebra u v).1 (j y),(trace C.algebra u v).2.comp L.extension⟩ :=
    ev_ext fun y => by
      rw [map_sum]
      refine .trans ?_ (congrArg (fun U : Mat => U u v) (evm_trace C (j y))).symm
      rw [traceField,Matrix.sum_apply]
      exact Finset.sum_congr rfl fun m _ => ha m m y
  have ht : (trace C.algebra u v).1 = fun p => traceField C p u v :=
    funext fun p => congrArg (fun U : Mat => U u v) (evm_trace C p)
  have hr : (a i - leafCurl (leafAlgebra C L) b i).1 = fun y => C.A i.succ (j y) u v -
      ∑ p, ∑ l, epsilon i p l * D J (C.leafE J j p) (fun z => B l z u v) y := funext fun y => by
    refine (map_sub (ev J y) _ _).trans ?_
    simp only [leafCurl,map_sum,map_smul,smul_eq_mul]
    rfl
  have h := congrArg (ev J x) (lap_remainder (leafAlgebra C L) hl i)
  rw [ev_lap,hr] at h
  refine h.trans ?_
  have hβ (m : Fin 3) : ev J x ((leafAlgebra C L).β m) = C.beta m (j x) := by
    rw [Connection.Words.LeafAlgebra.β,map_sum]
    rfl
  have hu (p l : Fin 3) : ev J x ((leafAlgebra C L).lap ((leafAlgebra C L).e p (b l)) -
      (leafAlgebra C L).e p ((leafAlgebra C L).lap (b l))) =
      operatorComm (C.laplacian L) (D J (C.leafE J j p)) (fun y => B l y u v) x := by
    rw [map_sub,ev_lap]
    refine congrArg₂ (· - ·) rfl ?_
    change D J (C.leafE J j p) ((leafAlgebra C L).lap (b l)).1 x = _
    rw [lap_val]
  have hd (m h : Fin 3) : ev J x ((leafAlgebra C L).e h (a m)) =
      matrix (D I (C.e h.succ)) (C.A m.succ) (j x) u v := ha m h x
  rw [map_sub,map_sub,map_add,hs]
  simp only [map_sum,map_mul,map_smul,hβ,hu,hd,smul_eq_mul]
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ rfl) rfl) rfl
  refine (leaf_derivative C L (trace C.algebra u v) i x).trans ?_
  rw [ht]
  rfl

end Leaf

end Curvature.Recovery.SpatialSource
