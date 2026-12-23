import Curvature.Recovery.Order.TimeLists

/-!
# One time derivative of the spatial source

Lemma `st:a25-temporal-remainder:source`. The commutator of the normal derivative with the leaf
Laplacian gives the equation for `w = TE₀`. The product rule and the time bracket identify the time
derivatives of the five classes of the source `ΔE₀` with the polynomials of the table, so each class
contributes one fixed linear map of its list of products.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.TimeSource

open Connection (D FrameAlgebra Level Mat Setting ev operatorComm smoothAlgebra)

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The time bracket applied to two spatial derivatives. -/
theorem second_bracket (p q : Fin 3) (f : B) : E.T (E.d p (E.d q f)) =
    E.d p (E.d q (E.T f)) + E.d p (E.a q) * E.T f + E.a q * E.d p (E.T f) +
      ∑ h, E.d p (E.R q h) * E.d h f + ∑ h, E.R q h * E.d p (E.d h f) +
        E.a p * (E.d q (E.T f) + E.a q * E.T f + ∑ h, E.R q h * E.d h f) +
          ∑ h, E.R p h * E.d h (E.d q f) := by
  have h : E.d p (∑ h, E.R q h * E.d h f) =
      ∑ h, E.d p (E.R q h) * E.d h f + ∑ h, E.R q h * E.d p (E.d h f) := by
    rw [map_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [E.time_space p,E.time_space q,map_add,map_add,h,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

end Algebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

section Rules

variable {κ κ' : Type*} {U : M → κ → ℝ} {V : M → κ' → ℝ}

/-- The product rule for the normal derivative. -/
theorem time_tensor (hU : SmoothArray I U) (hV : SmoothArray I V) (p : M) (b : κ × κ') :
    time C (tensorField U V) p b = time C U p b.1 * V p b.2 + U p b.1 * time C V p b.2 := by
  let u : smoothAlgebra I M := ⟨fun q => U q b.1,hU b.1⟩
  let v : smoothAlgebra I M := ⟨fun q => V q b.2,hV b.2⟩
  have h : C.algebra.T (u * v) = C.algebra.T u * v + u * C.algebra.T v := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm v]
  have h' : ev I p (C.algebra.T u * v + u * C.algebra.T v) =
      ev I p (C.algebra.T u) * ev I p v + ev I p u * ev I p (C.algebra.T v) := by
    rw [map_add,map_mul,map_mul]
  exact (congrArg (ev I p) h).trans h'

/-- `T d_iU = d_iTU + a_i TU + R_i^h d_hU` -/
theorem time_gradient (hU : SmoothArray I U) (p : M) (i : Fin 3) (b : κ) :
    time C (grad C U) p (i,b) = grad C (time C U) p (i,b) + C.a i p * time C U p b +
      ∑ h, C.R i h p * grad C U p (h,b) := by
  let u : smoothAlgebra I M := ⟨fun q => U q b,hU b⟩
  have h := congrArg (ev I p) (C.algebra.time_space i u)
  simp only [map_add,map_mul,map_sum,C.ev_a,C.ev_R] at h
  exact h

theorem jet_second (U : M → κ → ℝ) (p : M) (w : Fin 2 → Fin 3) (b : κ) :
    jet C 2 U p (w,b) = C.d (fun q => C.d (fun z => U z b) q (w 1)) p (w 0) := by
  rw [jet_apply,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

/-- The normal derivative of the second spatial derivatives. -/
theorem time_second (hU : SmoothArray I U) (p : M) (w : Fin 2 → Fin 3) (b : κ) :
    time C (jet C 2 U) p (w,b) = jet C 2 (time C U) p (![w 0,w 1],b) +
      C.d (C.a (w 1)) p (w 0) * time C U p b + C.a (w 1) p * grad C (time C U) p (w 0,b) +
      ∑ h, C.d (C.R (w 1) h) p (w 0) * grad C U p (h,b) +
      ∑ h, C.R (w 1) h p * jet C 2 U p (![w 0,h],b) +
      C.a (w 0) p * (grad C (time C U) p (w 1,b) + C.a (w 1) p * time C U p b +
        ∑ h, C.R (w 1) h p * grad C U p (h,b)) +
      ∑ h, C.R (w 0) h p * jet C 2 U p (![h,w 1],b) := by
  let u : smoothAlgebra I M := ⟨fun q => U q b,hU b⟩
  have h := congrArg (ev I p) (second_bracket C.algebra (w 0) (w 1) u)
  have ha : ev I p (C.algebra.d (w 0) (C.algebra.a (w 1))) = C.d (C.a (w 1)) p (w 0) :=
    congrArg (fun f => C.d f p (w 0)) (funext fun q => C.ev_a (p := q) (w 1))
  have hR (k : Fin 3) : ev I p (C.algebra.d (w 0) (C.algebra.R (w 1) k)) =
      C.d (C.R (w 1) k) p (w 0) :=
    congrArg (fun f => C.d f p (w 0)) (funext fun q => C.ev_R (p := q) (w 1) k)
  simp only [map_add,map_mul,map_sum,C.ev_a,C.ev_R,ha,hR] at h
  have he : time C (jet C 2 U) p (w,b) =
      ev I p (C.algebra.T (C.algebra.d (w 0) (C.algebra.d (w 1) u))) :=
    congrArg (fun f => C.T f p) (funext fun q => jet_second C U q w b)
  rw [he,h]
  simp only [jet_second]
  rfl

end Rules

/-! ### Evaluation of the polynomials -/

section Evaluation

variable (B : Fin 3 → M → Mat)

/-- The values of the fields at a point. -/
def valuesAt (p : M) : Values where
  A := spatialField C p
  full := connectionField C p
  a := accelerationField C p
  R := curvatureField C p
  TA := time C (spatialField C) p
  TB := time C (matrices B) p
  dR := grad C (curvatureField C) p
  dA := grad C (spatialField C) p
  dfull := grad C (connectionField C) p
  da := grad C (accelerationField C) p
  dTA := grad C (time C (spatialField C)) p
  dB := grad C (matrices B) p
  dTB := grad C (time C (matrices B)) p
  ddB := jet C 2 (matrices B) p
  ddTB := jet C 2 (time C (matrices B)) p

variable (p : M)

theorem bracket_value (i h : Fin 3) : Values.bracket i h (valuesAt C B p) = C.R i h p :=
  C.ev_R (p := p) i h

theorem dbracket_value (l i h : Fin 3) :
    Values.dbracket l i h (valuesAt C B p) = C.d (C.R i h) p l := by
  have h₁ : ev I p (C.algebra.d l (C.algebra.R i h)) = C.d (C.R i h) p l :=
    congrArg (fun f => C.d f p l) (funext fun q => C.ev_R (p := q) i h)
  rw [← h₁,FrameAlgebra.R,FrameAlgebra.k,FrameAlgebra.q,map_add,map_neg,map_add,map_neg]
  rfl

theorem timeA_value (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    Values.timeA b (valuesAt C B p) = time C (grad C (spatialField C)) p b := by
  obtain ⟨i,b⟩ := b
  have hA : SmoothArray I (spatialField C) := fun a => C.smooth_A a.1.succ a.2.1 a.2.2
  refine .trans ?_ (time_gradient C hA p i b).symm
  simp only [Values.timeA,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,bracket_value]
  rfl

variable {B} (hB : ∀ l u v, SmoothScalar I fun q => B l q u v)
include hB

theorem timeB_value (b : Fin 3 × Fin 3 × Fin 4 × Fin 4) :
    Values.timeB b (valuesAt C B p) = time C (grad C (matrices B)) p b := by
  obtain ⟨i,b⟩ := b
  refine .trans ?_ (time_gradient C (U := matrices B) (fun a => hB a.1 a.2.1 a.2.2) p i b).symm
  simp only [Values.timeB,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,bracket_value]
  rfl

theorem timeSecond_value (w : Fin 2 → Fin 3) (b : Fin 3 × Fin 4 × Fin 4) :
    Values.timeSecond (w 0) (w 1) b (valuesAt C B p) = time C (jet C 2 (matrices B)) p (w,b) := by
  have hb := timeB_value C p hB (w 1,b)
  rw [time_gradient C (U := matrices B) (fun a => hB a.1 a.2.1 a.2.2) p (w 1) b] at hb
  rw [time_second C (U := matrices B) (fun a => hB a.1 a.2.1 a.2.2) p w b]
  simp only [Values.timeSecond,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,bracket_value,
    dbracket_value,hb]
  rfl

omit hB in
theorem timeR_value (hv : C.metric.Vacuum) (b : (Fin 4 × Fin 4) × Fin 4 × Fin 4) :
    Values.timeR b (valuesAt C B p) = time C (curvatureField C) p b :=
  (congrFun (curvature_evolution C hv p) b).symm

end Evaluation

/-! ### The classes and the rows of the table -/

section Arrays

variable (B : Fin 3 → M → Mat)

/-- `𝐑 dB` -/
def classOne := tensorField (curvatureField C) (grad C (matrices B))
/-- `dA dB` -/
def classTwo := tensorField (grad C (spatialField C)) (grad C (matrices B))
/-- `A d²B` -/
def classThree := tensorField (spatialField C) (jet C 2 (matrices B))
/-- `A²dB` -/
def classFour :=
  tensorField (tensorField (spatialField C) (spatialField C)) (grad C (matrices B))
/-- `A dA` -/
def classFive := tensorField (spatialField C) (grad C (spatialField C))

/-- `(d𝐑)dB, 𝐑 dTB, 𝒜 𝐑 dB, a 𝐑 TB` -/
def tableOne := joined (tensorField (grad C (curvatureField C)) (grad C (matrices B)))
  (joined (tensorField (curvatureField C) (grad C (time C (matrices B))))
    (joined (tensorField (connectionField C)
        (tensorField (curvatureField C) (grad C (matrices B))))
      (tensorField (accelerationField C)
        (tensorField (curvatureField C) (time C (matrices B))))))
/-- `dTA dB, dA dTB, a TA dB, 𝒜 dA dB, a dA TB` -/
def tableTwo := joined (tensorField (grad C (time C (spatialField C))) (grad C (matrices B)))
  (joined (tensorField (grad C (spatialField C)) (grad C (time C (matrices B))))
    (joined (tensorField (accelerationField C)
        (tensorField (time C (spatialField C)) (grad C (matrices B))))
      (joined (tensorField (connectionField C)
          (tensorField (grad C (spatialField C)) (grad C (matrices B))))
        (tensorField (accelerationField C)
          (tensorField (grad C (spatialField C)) (time C (matrices B)))))))
/-- `TA d²B, A d²TB, A da TB, A a dTB, A d𝒜 dB, A 𝒜 d²B, A a²TB, A a 𝒜 dB` -/
def tableThree := joined (tensorField (time C (spatialField C)) (jet C 2 (matrices B)))
  (joined (tensorField (spatialField C) (jet C 2 (time C (matrices B))))
    (joined (tensorField (spatialField C)
        (tensorField (grad C (accelerationField C)) (time C (matrices B))))
      (joined (tensorField (spatialField C)
          (tensorField (accelerationField C) (grad C (time C (matrices B)))))
        (joined (tensorField (spatialField C)
            (tensorField (grad C (connectionField C)) (grad C (matrices B))))
          (joined (tensorField (spatialField C)
              (tensorField (connectionField C) (jet C 2 (matrices B))))
            (joined (tensorField (spatialField C) (tensorField (accelerationField C)
                (tensorField (accelerationField C) (time C (matrices B)))))
              (tensorField (spatialField C) (tensorField (accelerationField C)
                (tensorField (connectionField C) (grad C (matrices B)))))))))))
/-- `A TA dB, A²dTB, A²a TB, A²𝒜 dB` -/
def tableFour := joined (tensorField (spatialField C)
    (tensorField (time C (spatialField C)) (grad C (matrices B))))
  (joined (tensorField (tensorField (spatialField C) (spatialField C))
      (grad C (time C (matrices B))))
    (joined (tensorField (tensorField (spatialField C) (spatialField C))
        (tensorField (accelerationField C) (time C (matrices B))))
      (tensorField (tensorField (spatialField C) (spatialField C))
        (tensorField (connectionField C) (grad C (matrices B))))))
/-- `TA dA, A dTA, A a TA, A 𝒜 dA` -/
def tableFive := joined (tensorField (time C (spatialField C)) (grad C (spatialField C)))
  (joined (tensorField (spatialField C) (grad C (time C (spatialField C))))
    (joined (tensorField (spatialField C)
        (tensorField (accelerationField C) (time C (spatialField C))))
      (tensorField (spatialField C)
        (tensorField (connectionField C) (grad C (spatialField C))))))

end Arrays

section Classes

variable {B : Fin 3 → M → Mat} (hB : ∀ l u v, SmoothScalar I fun q => B l q u v)
  (hv : C.metric.Vacuum) (p : M)

theorem smooth_spatial : SmoothArray I (spatialField C) :=
  fun a => C.smooth_A a.1.succ a.2.1 a.2.2

include hB hv in
theorem time_one : time C (classOne C B) p = fun b => Values.timeOne b (valuesAt C B p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  funext b
  refine (time_tensor C (fields_smooth C).2.2.2.1 hb.grad p b).trans ?_
  rw [← timeR_value C p (B := B) hv,← timeB_value C p hB]
  rfl

include hB in
theorem time_two : time C (classTwo C B) p = fun b => Values.timeTwo b (valuesAt C B p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  funext b
  refine (time_tensor C (smooth_spatial C).grad hb.grad p b).trans ?_
  rw [← timeA_value C B p,← timeB_value C p hB]
  rfl

include hB in
theorem time_three : time C (classThree C B) p =
    fun b => Values.timeThree b (valuesAt C B p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  funext ⟨b,w,b'⟩
  refine (time_tensor C (smooth_spatial C) (hb.jet 2) p (b,w,b')).trans ?_
  rw [← timeSecond_value C p hB w b']
  rfl

include hB in
theorem time_four : time C (classFour C B) p = fun b => Values.timeFour b (valuesAt C B p) := by
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hA := smooth_spatial C
  funext b
  refine (time_tensor C (hA.tensor hA) hb.grad p b).trans ?_
  rw [time_tensor C hA hA p b.1,← timeB_value C p hB]
  change _ = spatialField C p b.1.2 * (time C (spatialField C) p b.1.1 *
    grad C (matrices B) p b.2) + spatialField C p b.1.1 * (time C (spatialField C) p b.1.2 *
      grad C (matrices B) p b.2) + spatialField C p b.1.1 * spatialField C p b.1.2 *
        Values.timeB b.2 (valuesAt C B p)
  simp only [tensorField]
  ring

theorem time_five : time C (classFive C) p = fun b => Values.timeFive b (valuesAt C B p) := by
  funext b
  refine (time_tensor C (smooth_spatial C) (smooth_spatial C).grad p b).trans ?_
  rw [← timeA_value C B p]
  rfl

end Classes

end Curvature.Recovery.TimeSource
