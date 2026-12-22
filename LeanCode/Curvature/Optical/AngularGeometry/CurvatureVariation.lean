import Curvature.Optical.AngularGeometry.Transport
import Curvature.Optical.AngularGeometry.NullCurvature

/-!
# The angular variation of the null curvature of an optical family

The curvature form of the slab satisfies the vacuum symmetries at every point, including
the caps. The pointwise variation `st:a16-null-curvature:angular` therefore applies to
the components `α` and `β` of an optical family. It is stated both in a positive screen
frame and as an identity of tensors, with the area form for `ε`.
-/

open Filter Set Module
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Bel (value volume)
open Bel.Null (Index Vector Square axis outgoing incoming vectorSq squareSq)
open NullCurvature

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

namespace LocalMetric

variable (P : LocalMetric V Θ)

/-- The covariant curvature as a four-linear form. -/
def riem (z : V) : V [×4]→L[ℝ] ℝ :=
  Chart.prependSlot (E := V) (F := Lin V (Lin V V)) 3
    (Chart.prependSlot (E := V) (F := Lin V V) 2 (Chart.lowerEnd (P.g z))) (P.Rop z)

variable [FiniteDimensional ℝ V]

/-- The curvature in the tensor convention of the null decomposition. -/
def curv (z : V) : Tensor V 0 4 := tensorOf (P.riem z)

variable {P}

theorem value_curv (z X Y Z U : V) : value (P.curv z) X Y Z U = P.four z X Y Z U :=
  value_tensorOf _ _ _ _ _

omit [FiniteDimensional ℝ V] in
private theorem repr_eq {G : Form V} {L : V ≃ₗ[ℝ] Dual ℝ V} (hL : L.toLinearMap = G.toBilinForm)
    {b : Basis Slot ℝ V} (hb : Observer.LorentzFrame L.toLinearMap b 0) (X : V) (i : Slot) :
    b.repr X i = WeylArray.sign i * G X (b i) := by
  have hg (i j : Slot) : G (b i) (b j) = if i = j then (if i = 0 then -1 else 1) else 0 := by
    have h := hb i j
    rwa [hL] at h
  conv_rhs => rw [← b.sum_repr X]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,hg]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
  by_cases h : i = 0 <;> simp [h,WeylArray.sign]

variable [CompleteSpace V]

/-- The vacuum curvature of the slab is a Weyl form, also at its caps. -/
theorem weyl (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) {z : V} (hz : z ∈ P.toPatch.K)
    {L : V ≃ₗ[ℝ] Dual ℝ V} (hL : L.toLinearMap = (P.g z).toBilinForm)
    {b : Basis Slot ℝ V} (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    Bel.IsWeyl L (P.curv z) := by
  have h (i j k l : Slot) : Bel.entries b (P.curv z) i j k l =
      P.four z (b i) (b j) (b k) (b l) := by rw [Bel.entries_apply,value_curv]
  have ha : PairSymm (Bel.entries b (P.curv z)) :=
    ⟨⟨fun _ _ _ _ => by rw [h,h,four_swap_first],
      fun _ _ _ _ => by rw [h,h,four_swap_last hz]⟩,
      fun _ _ _ _ => by rw [h,h,four_pair hz]⟩
  apply Bel.isWeyl_of_entries hb
  refine ⟨ha,fun i j k l => ?_,fun j l => ?_⟩
  · rw [← Bel.cyclic_reorder ha,h,h,h,four_cyclic hz]
  · have hr := ricci_zero hv hz (b j) (b l)
    rw [ricci,← Chart.traceL_apply,Chart.traceL_eq_sum _ b] at hr
    simp only [WeylArray.ricci,h]
    rw [← hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [repr_eq hL hb]
    rfl

end LocalMetric

namespace LocalOptics

variable (P : LocalOptics V Θ) {q : V × Θ} (ϑ : Θ)

/-- A positive orthonormal frame `T,e₁,e₂,N` at a point and an angle. The orientation is
the one with `vol(T,N,e₁,e₂) = 1`. -/
structure Frame (q : V × Θ) (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot)
    (b : Basis Slot ℝ V) : Prop where
  flat : L.toLinearMap = (P.g q.1).toBilinForm
  frame : Observer.LorentzFrame L.toLinearMap b 0
  time : b 0 = P.T q.1
  normal : b 3 = P.N q
  positive : volume L o ![b 0,b 3,axis b 0,axis b 1] = 1

variable {P} {L : V ≃ₗ[ℝ] Dual ℝ V} {o : Orientation ℝ V Slot} {b : Basis Slot ℝ V}

namespace Frame

variable (h : P.Frame q L o b)
include h

theorem orientation : b.orientation = o := ScreenAlgebra.orientation h.frame h.positive

theorem outgoing_eq : outgoing b = P.L q := by rw [outgoing,h.time,h.normal,N]; abel
theorem incoming_eq : incoming b = P.B q := by rw [incoming,h.time,h.normal]; rfl

theorem pair (i j : Slot) :
    P.g q.1 (b i) (b j) = if i = j then (if i = 0 then -1 else 1) else 0 := by
  have hf := h.frame i j
  rwa [h.flat] at hf

theorem screen (a : Index) : P.proj q (axis b a) = axis b a := by
  rw [proj_apply,← h.time,← h.normal,axis,h.pair,h.pair]
  fin_cases a <;> simp

theorem proj_time : P.proj q (b 0) = 0 := by
  rw [proj_apply,← h.time,← h.normal,h.pair,h.pair]
  simp

theorem proj_normal : P.proj q (b 3) = 0 := by
  rw [proj_apply,← h.time,← h.normal,h.pair,h.pair]
  simp

/-- Projected covectors agree when they agree on the screen frame. -/
theorem ext_one {a c : V →L[ℝ] ℝ} (ha : ∀ X, a (P.proj q X) = a X) (hc : ∀ X, c (P.proj q X) = c X)
    (he : ∀ i, a (axis b i) = c (axis b i)) : a = c := by
  apply ContinuousLinearMap.coe_inj.mp
  refine b.ext fun i => ?_
  change a (b i) = c (b i)
  fin_cases i
  · change a (b 0) = c (b 0)
    rw [← ha,← hc,h.proj_time,map_zero,map_zero]
  · exact he 0
  · exact he 1
  · change a (b 3) = c (b 3)
    rw [← ha,← hc,h.proj_normal,map_zero,map_zero]

/-- Projected forms agree when they agree on the screen frame. -/
theorem ext_two {A C : Form V} (hA : ∀ X Y, A (P.proj q X) (P.proj q Y) = A X Y)
    (hC : ∀ X Y, C (P.proj q X) (P.proj q Y) = C X Y)
    (he : ∀ i j, A (axis b i) (axis b j) = C (axis b i) (axis b j)) : A = C := by
  have hz (D : Form V) (hD : ∀ X Y, D (P.proj q X) (P.proj q Y) = D X Y) (X : V)
      (hX : P.proj q X = 0) (Y : V) : D X Y = 0 ∧ D Y X = 0 := by
    rw [← hD X Y,← hD Y X,hX,map_zero,map_zero,zero_apply]
    exact ⟨rfl,rfl⟩
  apply ContinuousLinearMap.coe_inj.mp
  refine b.ext fun i => ContinuousLinearMap.coe_inj.mp (b.ext fun j => ?_)
  change A (b i) (b j) = C (b i) (b j)
  have h0 := h.proj_time
  have h3 := h.proj_normal
  fin_cases i
  · exact ((hz A hA _ h0 _).1).trans ((hz C hC _ h0 _).1).symm
  · fin_cases j
    · exact ((hz A hA _ h0 _).2).trans ((hz C hC _ h0 _).2).symm
    · exact he 0 0
    · exact he 0 1
    · exact ((hz A hA _ h3 _).2).trans ((hz C hC _ h3 _).2).symm
  · fin_cases j
    · exact ((hz A hA _ h0 _).2).trans ((hz C hC _ h0 _).2).symm
    · exact he 1 0
    · exact he 1 1
    · exact ((hz A hA _ h3 _).2).trans ((hz C hC _ h3 _).2).symm
  · exact ((hz A hA _ h3 _).1).trans ((hz C hC _ h3 _).1).symm

end Frame

section Tensors

variable (P) [FiniteDimensional ℝ V]

/-- The dual component `σ = ¼(⋆R)(B,L,B,L)`. -/
def sigma (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (q : V × Θ) : ℝ :=
  (1/4) * value (Bel.leftDual L o (P.curv q.1)) (P.B q) (P.L q) (P.B q) (P.L q)

/-- The rotated covector `X ↦ vol(T,N,X,W)`, with components `ε_{AJ}W_J`. -/
def rotated (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (q : V × Θ) (W : V) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((volume L o).toMultilinearMap.toLinearMap ![P.T q.1,P.N q,0,W] (2 : Slot))

/-- The curvature term `2(W♭⊗β+β⊗W♭-β(W)γ)` of the shear equation. -/
def curvAlpha (q : V × Θ) : Form V :=
  (2:ℝ) • ((P.g q.1 (P.W ϑ q)).smulRight (P.beta q) + (P.beta q).smulRight (P.g q.1 (P.W ϑ q)) -
    P.beta q (P.W ϑ q) • (P.jet q).gamma)

/-- The curvature term `½(3ρW♭+3σε(·,W)-α(·,W))` of the torsion equation. -/
def curvBeta (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (q : V × Θ) : V →L[ℝ] ℝ :=
  (1/2:ℝ) • ((3 * P.rho q) • P.g q.1 (P.W ϑ q) + (3 * P.sigma L o q) • P.rotated L o q (P.W ϑ q) -
    (P.alpha q).flip (P.W ϑ q))

variable {P}

theorem rotated_apply (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (q : V × Θ) (W X : V) :
    P.rotated L o q W X = volume L o ![P.T q.1,P.N q,X,W] := by
  change (volume L o) (Function.update ![P.T q.1,P.N q,0,W] (2 : Slot) X) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem alpha_value (q : V × Θ) (X Y : V) : P.alpha q X Y =
    value (P.curv q.1) (P.L q) (P.proj q X) (P.L q) (P.proj q Y) := by
  rw [LocalMetric.value_curv]; rfl

theorem beta_value (q : V × Θ) (X : V) : P.beta q X =
    (1/2) * value (P.curv q.1) (P.proj q X) (P.L q) (P.B q) (P.L q) := by
  rw [LocalMetric.value_curv]; rfl

theorem rho_value (q : V × Θ) : P.rho q =
    (1/4) * value (P.curv q.1) (P.B q) (P.L q) (P.B q) (P.L q) := by
  rw [LocalMetric.value_curv]; rfl

namespace Frame

variable (h : P.Frame q L o b)
include h

theorem alpha (a c : Index) :
    P.alpha q (axis b a) (axis b c) = Bel.Null.alpha b (P.curv q.1) a c := by
  rw [alpha_value,h.screen,h.screen,← h.outgoing_eq]
  rfl

theorem beta (a : Index) : P.beta q (axis b a) = Bel.Null.beta b (P.curv q.1) a := by
  rw [beta_value,h.screen,← h.outgoing_eq,← h.incoming_eq]
  rfl

theorem rho : P.rho q = Bel.Null.rho b (P.curv q.1) := by
  rw [rho_value,← h.outgoing_eq,← h.incoming_eq]
  rfl

theorem sigma : P.sigma L o q = Bel.Null.sigma b (P.curv q.1) L o := by
  rw [LocalOptics.sigma,← h.outgoing_eq,← h.incoming_eq]
  rfl

theorem rotated (W : V) (a : Index) : P.rotated L o q W (axis b a) =
    volume L o ![b 0,b 3,axis b a,W] := by
  rw [rotated_apply,h.time,h.normal]

omit [FiniteDimensional ℝ V] in
theorem gamma (a c : Index) : (P.jet q).gamma (axis b a) (axis b c) = ScreenAlgebra.delta a c := by
  change P.g q.1 (P.proj q (axis b a)) (P.proj q (axis b c)) = _
  rw [h.screen,h.screen,axis,axis,h.pair]
  fin_cases a <;> fin_cases c <;> simp [ScreenAlgebra.delta]

end Frame

variable [CompleteSpace V]

/-- The components of the rotated covector are `ε_{AJ}W_J`. -/
theorem Frame.rotated_sum (h : P.Frame q L o b) {W : V} (hW : P.proj q W = W) (a : Index)
    (hq : q ∈ P.R) : P.rotated L o q W (axis b a) =
      ∑ j, Bel.Null.J a j * P.g q.1 W (axis b j) := by
  have hT : P.g q.1 W (b 0) = 0 := by rw [← hW,h.time]; exact (laws hq).pair_T W
  have hN : P.g q.1 W (b 3) = 0 := by rw [← hW,h.normal]; exact (laws hq).pair_N W
  have he := vector_eq (G := P.g q.1) h.flat h.frame hT hN
  have hs (j : Index) : volume L o ![b 0,b 3,axis b a,axis b j] = Bel.Null.J a j :=
    ScreenAlgebra.epsilon_eq h.frame h.orientation a j
  have hu (X : V) : ![b 0,b 3,axis b a,X] = Function.update ![b 0,b 3,axis b a,0] (3 : Slot) X := by
    funext i
    fin_cases i <;> rfl
  rw [h.rotated]
  conv_lhs => rw [he]
  rw [vector,hu,AlternatingMap.map_update_add,AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul,← hu,← hu,hs,hs,Fin.sum_univ_two,smul_eq_mul,smul_eq_mul]
  ring

omit [FiniteDimensional ℝ V] in
theorem screen_alpha : P.Screen (fun q => two (P.alpha q)) := by
  have hR : P.Smooth (fun q => P.Rop q.1) := .lift P.toLocalMetric.smooth_Rop
  have hg : P.Smooth (fun q => (P.g q.1).flip (P.L q)) :=
    P.toLocalMetric.smooth_metric.flip.apply smooth_L
  have h₁ := (hg.clm (F := V →L[ℝ] ℝ) (G := (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] ℝ))
    (ContinuousLinearMap.compL ℝ V V ℝ)).comp (hR.apply smooth_L)
  exact .of_smooth (P := P) (F := fun q => two (((ContinuousLinearMap.compL ℝ V V ℝ
    ((P.g q.1).flip (P.L q))).comp (P.Rop q.1 (P.L q))))) (h₁.clm two)

end Tensors

end LocalOptics
end Curvature.Optical.AngularGeometry
