import Curvature.Recovery.Order.LeafArrays
import Curvature.Recovery.Order.SpatialLists

/-!
# The source of the remainder on a leaf

Lemma `st:a25-spatial-recovery:identity`. The explicit polynomial of the previous module is
evaluated at a point of the leaf. The second derivatives of `A` in `e_i 𝒟` disappear, since the
entries of `𝒟` are quadratic in `A` in a vacuum Coulomb frame. The last theorem has the source as
one fixed linear image of the products in the five classes.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃ u₄ u₅

namespace Curvature.Recovery.SpatialSource

open Connection (D Level Mat Setting comm ev matrix operatorComm smoothAlgebra)
open WeylArray (epsilon)

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : Connection.FrameAlgebra B)

/-- The product rule for the rotational entries of `𝒟`. -/
theorem derivative_space (h : E.Coulomb) (i a b : Fin 3) : E.d i (trace E a.succ b.succ) =
    ∑ j, (E.d i (E.β j) * E.r j a b + E.β j * E.d i (E.r j a b)) := by
  rw [trace_space E h,map_sum]
  exact Finset.sum_congr rfl fun j _ => Connection.der_mul _ _ _

/-- The product rule for the boost entries of `𝒟`. -/
theorem derivative_boost (h : ∀ l, E.momentum l = 0) (i b : Fin 3) :
    E.d i (trace E 0 b.succ) =
        -(∑ j, (E.d i (E.β j) * E.k j b + E.β j * E.d i (E.k j b))) -
          ∑ j, ∑ l, (E.d i (E.r j l b) * E.k j l + E.r j l b * E.d i (E.k j l)) ∧
      E.d i (trace E b.succ 0) =
        -(∑ j, (E.d i (E.β j) * E.k j b + E.β j * E.d i (E.k j b))) -
          ∑ j, ∑ l, (E.d i (E.r j l b) * E.k j l + E.r j l b * E.d i (E.k j l)) := by
  obtain ⟨h₁,h₂⟩ := trace_boost E h b
  rw [h₁,h₂]
  simp only [map_sub,map_neg,map_sum,Connection.der_mul,and_self]

end Algebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]

/-- The arrays of the source at a point of a leaf. -/
def valuesAt (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (B : Fin 3 → N → Mat) (x : N) :
    Values where
  A := spatialField C (j x)
  R := curvatureField C (j x)
  dA := grad C (spatialField C) (j x)
  dB b := D J (C.leafE J j b.1) (fun y => B b.2.1 y b.2.2.1 b.2.2.2) x
  ddB b := D J (C.leafE J j (b.1 0))
    (D J (C.leafE J j (b.1 1)) fun y => B b.2.1 y b.2.2.1 b.2.2.2) x

section Evaluation

variable (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (B : Fin 3 → N → Mat) (x : N)

local notation "𝐯" => valuesAt C J j B x

theorem r_value (i h k : Fin 3) : Values.r i h k 𝐯 = C.r i (j x) h k := rfl

theorem k_value (i k : Fin 3) : Values.k i k 𝐯 = C.k i k (j x) := by
  change -(C.A i.succ (j x) 0 k.succ) = _
  rw [(C.spatial_boost i k (j x)).1,neg_neg]

theorem c_value (l i h : Fin 3) : Values.c l i h 𝐯 = C.bracketEntry l i h (j x) := rfl

theorem β_value (h : Fin 3) : Values.β h 𝐯 = C.beta h (j x) := Finset.sum_apply _ _ _

theorem dr_value (l i h k : Fin 3) :
    Values.dr l i h k 𝐯 = ev I (j x) (C.algebra.d l (C.algebra.r i h k)) := rfl

theorem dk_value (l i k : Fin 3) :
    Values.dk l i k 𝐯 = ev I (j x) (C.algebra.d l (C.algebra.k i k)) := by
  have h : C.algebra.k i k = -C.algebra.A i.succ 0 k.succ := by rw [C.algebra.entry_k',neg_neg]
  rw [h,map_neg,map_neg]
  rfl

theorem dβ_value (l h : Fin 3) :
    Values.dβ l h 𝐯 = ev I (j x) (C.algebra.d l (C.algebra.β h)) := by
  rw [Connection.FrameAlgebra.β,map_sum,map_sum]
  exact Finset.sum_apply _ _ _

theorem dboost_value (i b : Fin 3) : Values.dboost i b 𝐯 =
    ev I (j x) (-(∑ m, (C.algebra.d i (C.algebra.β m) * C.algebra.k m b +
        C.algebra.β m * C.algebra.d i (C.algebra.k m b))) -
      ∑ m, ∑ l, (C.algebra.d i (C.algebra.r m l b) * C.algebra.k m l +
        C.algebra.r m l b * C.algebra.d i (C.algebra.k m l))) := by
  simp only [Values.dboost,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,
    map_sub,map_neg,map_sum,map_add,map_mul,dβ_value,dr_value,dk_value,β_value,r_value,k_value,
    C.ev_β,C.ev_r,C.ev_k]

theorem dtrace_value (hv : C.metric.Vacuum) (hc : C.Coulomb) (i : Fin 3) (α γ : Fin 4) :
    Values.dtrace i α γ 𝐯 = matrix (D I (C.e i.succ)) (traceField C) (j x) α γ := by
  have ht : matrix (D I (C.e i.succ)) (traceField C) (j x) α γ =
      ev I (j x) (C.algebra.d i (trace C.algebra α γ)) := by
    have h : (trace C.algebra α γ).1 = fun p => traceField C p α γ :=
      funext fun p => congrArg (fun U : Mat => U α γ) (evm_trace C p)
    rw [C.ev_d,h]
    rfl
  rw [ht]
  have hm := (C.algebra_vacuum hv).momentum
  cases α using Fin.cases with
  | zero =>
    cases γ using Fin.cases with
    | zero => rw [trace_zero,map_zero,map_zero]; rfl
    | succ b => rw [(derivative_boost C.algebra hm i b).1]; exact dboost_value C J j B x i b
  | succ a =>
    cases γ using Fin.cases with
    | zero => rw [(derivative_boost C.algebra hm i a).2]; exact dboost_value C J j B x i a
    | succ b =>
      rw [derivative_space C.algebra (C.algebra_coulomb hc)]
      change (∑ m, (Values.dβ i m * Values.r m a b + Values.β m * Values.dr i m a b)) 𝐯 = _
      simp only [Finset.sum_apply,Pi.add_apply,Pi.mul_apply,map_sum,map_add,map_mul,dβ_value,
        dr_value,β_value,r_value,C.ev_β,C.ev_r]

theorem first_value (p h : Fin 3) : Values.first p h 𝐯 = firstField C p h (j x) := by
  have hc (l : Fin 3) : ∑ κ : Fin 4, (C.A l.succ (j x) h.succ κ * C.A p.succ (j x) κ l.succ -
      C.A p.succ (j x) h.succ κ * C.A l.succ (j x) κ l.succ) =
      comm (C.A l.succ (j x)) (C.A p.succ (j x)) h.succ l.succ := by
    change _ = (C.A l.succ (j x) * C.A p.succ (j x) - C.A p.succ (j x) * C.A l.succ (j x)) _ _
    rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_sub_distrib]
  simp only [Values.first,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,c_value,β_value,
    r_value,firstField,← hc]
  rfl

end Evaluation

section Leaf

variable {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j) {B : Fin 3 → N → Mat} (hB : ∀ l u v, SmoothScalar J fun x => B l x u v)
include L hB

theorem commutator_value (p : Fin 3) (b : Fin 3 × Fin 4 × Fin 4) (x : N) :
    Values.commutator p b (valuesAt C J j B x) = operatorComm (C.laplacian L)
      (D J (C.leafE J j p)) (fun y => B b.1 y b.2.1 b.2.2) x := by
  rw [commutator_first C L (hB _ _ _)]
  simp only [Values.commutator,Finset.sum_apply,Pi.add_apply,Pi.mul_apply,c_value,first_value]
  rfl

/-- The equation for `ΔE_0` with the explicit polynomial. -/
theorem laplacian_source (hv : C.metric.Vacuum) (hc : C.Coulomb)
    (he : ∀ l u v x, -C.laplacian L (fun y => B l y u v) x = curlA C l (j x) u v)
    (a : Fin 3 × Fin 4 × Fin 4) (x : N) :
    C.laplacian L (fun y => C.A a.1.succ (j y) a.2.1 a.2.2 -
        ∑ p, ∑ l, epsilon a.1 p l *
          D J (C.leafE J j p) (fun z => B l z a.2.1 a.2.2) y) x =
      Values.source a (valuesAt C J j B x) := by
  rw [laplacian_error C L hB he]
  simp only [Values.source,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul,commutator_value C L hB,dtrace_value C J j B x hv hc,c_value,β_value]
  rfl

end Leaf

/-- **Lemma** `st:a25-spatial-recovery:identity`, the component identities. The first part has the
entries of `𝒟 = ∑ e_j A_j`, and the second one the equation for `ΔA_i` with
`H_ji = F_ji + c_ji^h A_h - [A_j,A_i]`. On a leaf follow the commutator `U_q = [Δ,e_q]` on smooth
functions and the equation for `ΔE_0`, where `E_0 = A - curl B` for a smooth potential of the
leaf. -/
theorem spatial_identity (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    (∀ p, (∀ a b : Fin 3, traceField C p a.succ b.succ = ∑ j, C.beta j p * C.r j p a b) ∧
      (∀ b : Fin 3, traceField C p 0 b.succ =
          -(∑ j, C.beta j p * C.k j b p) - ∑ j, ∑ h, C.r j p h b * C.k j h p ∧
        traceField C p b.succ 0 =
          -(∑ j, C.beta j p * C.k j b p) - ∑ j, ∑ h, C.r j p h b * C.k j h p) ∧
      traceField C p 0 0 = 0) ∧
    (∀ (i : Fin 3) p, matrix C.lap (C.A i.succ) p =
      ∑ j : Fin 3, matrix (D I (C.e j.succ)) (curlField C j i) p +
        matrix (D I (C.e i.succ)) (traceField C) p +
        ∑ j : Fin 3, ∑ h : Fin 3, C.bracketEntry j i h p •
          matrix (D I (C.e h.succ)) (C.A j.succ) p -
        ∑ j : Fin 3, C.beta j p • matrix (D I (C.e j.succ)) (C.A i.succ) p) ∧
    ∀ {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
      (L : Level I J t s j),
      (∀ {f : N → ℝ}, SmoothScalar J f → ∀ (q : Fin 3) x,
        operatorComm (C.laplacian L) (D J (C.leafE J j q)) f x =
          ∑ l, ∑ h, C.bracketEntry l q h (j x) *
              (D J (C.leafE J j l) (D J (C.leafE J j h) f) x +
                D J (C.leafE J j h) (D J (C.leafE J j l) f) x) +
            ∑ h, firstField C q h (j x) * D J (C.leafE J j h) f x) ∧
      ∀ {B : Fin 3 → N → Mat}, (∀ l u v, SmoothScalar J fun x => B l x u v) →
        (∀ l u v x, -C.laplacian L (fun y => B l y u v) x = curlA C l (j x) u v) →
        ∀ (i : Fin 3) (u v : Fin 4) x, C.laplacian L (fun y => C.A i.succ (j y) u v -
            ∑ p, ∑ l, epsilon i p l * D J (C.leafE J j p) (fun z => B l z u v) y) x =
          matrix (D I (C.e i.succ)) (traceField C) (j x) u v +
            ∑ m : Fin 3, ∑ h : Fin 3, C.bracketEntry m i h (j x) *
              matrix (D I (C.e h.succ)) (C.A m.succ) (j x) u v -
            ∑ m : Fin 3, C.beta m (j x) * matrix (D I (C.e m.succ)) (C.A i.succ) (j x) u v -
            ∑ p, ∑ l, epsilon i p l *
              operatorComm (C.laplacian L) (D J (C.leafE J j p)) (fun y => B l y u v) x :=
  ⟨fun p => ⟨trace_field_space C p hc,trace_field_boost C p hv,trace_field_zero C p⟩,
    fun i p => laplacian_connection C p i,fun L => ⟨fun hf => commutator_first C L hf,
      fun hB he => laplacian_error C L hB he⟩⟩

/-- **Lemma** `st:a25-spatial-recovery:identity`, the last assertion. One linear map, chosen before
the slab, the leaf and the potential, gives `ΔE_0` from the products `𝐑 dB`, `dA dB`, `A d²B`,
`A² dB` and `A dA`. -/
theorem source_class : ∃ Φ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ,
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) {K : Type u₄} {N : Type u₅} [TopologicalSpace K] [TopologicalSpace N]
      [ChartedSpace K N] {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ}
      {j : N → M} (L : Level I J t s j) {B : Fin 3 → N → Mat},
      C.metric.Vacuum → C.Coulomb → (∀ l u v, SmoothScalar J fun x => B l x u v) →
      (∀ l u v x, -C.laplacian L (fun y => B l y u v) x = curlA C l (j x) u v) →
      ∀ x, (fun a : Fin 3 × Fin 4 × Fin 4 =>
        C.laplacian L (fun y => C.A a.1.succ (j y) a.2.1 a.2.2 - ∑ p, ∑ l, epsilon a.1 p l *
          D J (C.leafE J j p) (fun z => B l z a.2.1 a.2.2) y) x) =
        Φ (sourceProducts (valuesAt C J j B x)) := by
  obtain ⟨Φ,hΦ⟩ := Values.exists_source
  exact ⟨Φ,fun C => fun L => fun hv hc hB he x =>
    (funext fun a => laplacian_source C L hB hv hc he a x).trans (hΦ _)⟩

end Curvature.Recovery.SpatialSource
