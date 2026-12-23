import Curvature.Connection.Equations.Product
import Curvature.Coulomb.Data.LeafSplitting
import Curvature.Optical.Lapse.Leaf.Lengths

/-!
# Spatial derivative of the curvature source

Lemma `st:fd042-1:curvature-source`. For an orthonormal frame E of a leaf the external one-form
`F_ab(X) = 𝐠(𝐑(T,X)E_b,E_a)` satisfies `|F| ≤ |𝐑|` and `|∇F| ≤ |D𝐑| + (3|k| + 2|Γ|)|𝐑|`. The
product rule on the product manifold is evaluated in the frame `(T,E)`, where fixing a slot or
restricting an index only removes squares.
-/

open Filter Module Set Manifold IsManifold Function
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Optical.Lapse (arrayNorm_injective arrayNorm_neg)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_add arrayNorm_reindex arrayNorm_product
  arrayNorm_contract)
open Sobolev (axis)

section Product

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {X Y Z W : ∀ p : M, TangentSpace I p}

/-- The product rule for the curvature evaluated on four smooth fields. -/
theorem four_product (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hX : SmoothField I X) (hY : SmoothField I Y) (hZ : SmoothField I Z) (hW : SmoothField I W)
    (p : M) (u : TangentSpace I p) :
    mvfderiv I (fun q => hg.four q (X q) (Y q) (Z q) (W q)) p u =
      hg.jet 1 p ![u,X p,Y p,Z p,W p] + hg.four p (hg.vectorDerivative X p u) (Y p) (Z p) (W p) +
        hg.four p (X p) (hg.vectorDerivative Y p u) (Z p) (W p) +
        hg.four p (X p) (Y p) (hg.vectorDerivative Z p u) (W p) +
        hg.four p (X p) (Y p) (Z p) (hg.vectorDerivative W p u) := by
  have he : (fun q => hg.four q (X q) (Y q) (Z q) (W q)) =
      fun q => g q (hg.mixed q (X q) (Y q) (W q)) (Z q) := funext fun q => hg.lower_mixed _ _ _ _
  rw [he,hg.pair_deriv (Connection.mixed_smooth hg ha hX hY hW) hZ,
    Connection.mixed_product hg ha hX hY hW,hg.lower_mixedDerivative]
  simp only [map_add,_root_.add_apply,hg.lower_mixed]
  ring

theorem four_smooth (hg : SmoothMetric I g) (ha : HasChartExtensions I I (id : M → M))
    (hX : SmoothField I X) (hY : SmoothField I Y) (hZ : SmoothField I Z) (hW : SmoothField I W) :
    SmoothScalar I fun q => hg.four q (X q) (Y q) (Z q) (W q) := by
  have he : (fun q => hg.four q (X q) (Y q) (Z q) (W q)) =
      fun q => g q (hg.mixed q (X q) (Y q) (W q)) (Z q) := funext fun q => hg.lower_mixed _ _ _ _
  rw [he]
  exact hg.smooth_pair (Connection.mixed_smooth hg ha hX hY hW) hZ

omit [IsManifold I ∞ M] in
/-- The curvature operator is linear in each entry. -/
theorem four_linear [IsManifold I 1 M] (hg : SmoothMetric I g) (p : M) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (v : ι → TangentSpace I p) (x y z : TangentSpace I p) :
    hg.four p (∑ i ∈ s, c i • v i) x y z = ∑ i ∈ s, c i * hg.four p (v i) x y z ∧
    hg.four p x (∑ i ∈ s, c i • v i) y z = ∑ i ∈ s, c i * hg.four p x (v i) y z ∧
    hg.four p x y (∑ i ∈ s, c i • v i) z = ∑ i ∈ s, c i * hg.four p x y (v i) z ∧
    hg.four p x y z (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * hg.four p x y z (v i) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
  simp only [SmoothMetric.lower_mixed,SmoothMetric.mixed,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul]

omit [IsManifold I ∞ M] in
theorem four_sub [IsManifold I 1 M] (hg : SmoothMetric I g) (p : M) (c : ℝ)
    (v w x y z : TangentSpace I p) :
    hg.four p (-v) x y z = -hg.four p v x y z ∧
    hg.four p x (v - c • w) y z = hg.four p x v y z - c * hg.four p x w y z ∧
    hg.four p x y (v - c • w) z = hg.four p x y v z - c * hg.four p x y w z ∧
    hg.four p x y z (v - c • w) = hg.four p x y z v - c * hg.four p x y z w := by
  refine ⟨?_,?_,?_,?_⟩ <;>
  simp only [SmoothMetric.lower_mixed,SmoothMetric.mixed,map_sub,map_neg,map_smul,
    _root_.sub_apply,_root_.neg_apply,_root_.smul_apply,smul_eq_mul]

theorem four_self (hg : SmoothMetric I g) (p : M) (u v w : TangentSpace I p) :
    hg.four p u u v w = 0 := by
  have h := hg.four_swap_first u u v w
  linarith

end Product

section Arrays

private abbrev I₃ := Fin 3 × Fin 3 × Fin 3
private abbrev I₄ := Fin 3 × Fin 3 × Fin 3 × Fin 3

private theorem norm_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ι → κ)
    (hφ : Injective φ) (R : κ → ℝ) : arrayNorm (fun x => R (φ x)) ≤ arrayNorm R :=
  arrayNorm_injective hφ R

private theorem norm_six {ι : Type*} [Fintype ι] (a b c d e f : ι → ℝ) :
    arrayNorm (fun x => a x - b x + c x - d x + e x - f x) ≤ arrayNorm a + arrayNorm b +
      arrayNorm c + arrayNorm d + arrayNorm e + arrayNorm f := by
  have he : (fun x => a x - b x + c x - d x + e x - f x) =
      a + (fun x => -b x) + c + (fun x => -d x) + e + fun x => -f x := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [he]
  refine (arrayNorm_add _ _).trans ?_
  rw [arrayNorm_neg f]
  gcongr
  refine (arrayNorm_add _ _).trans ?_
  gcongr
  refine (arrayNorm_add _ _).trans ?_
  rw [arrayNorm_neg d]
  gcongr
  refine (arrayNorm_add _ _).trans ?_
  gcongr
  refine (arrayNorm_add _ _).trans ?_
  rw [arrayNorm_neg b]

/-- The array of `∇F` in an adapted frame. -/
theorem curvature_array (κ : Fin 3 × Fin 3 → ℝ) (G : Fin 3 × Fin 3 × Fin 3 → ℝ)
    (R : (Fin 4 → Fin 4) → ℝ) (D : (Fin 5 → Fin 4) → ℝ) :
    arrayNorm (fun x : Fin 3 × Fin 3 × Fin 3 × Fin 3 =>
      D ![x.1.succ,0,x.2.1.succ,x.2.2.1.succ,x.2.2.2.succ] -
        ∑ d, κ (x.1,d) * R ![d.succ,x.2.1.succ,x.2.2.1.succ,x.2.2.2.succ] +
        ∑ d, G (x.1,d,x.2.2.1) * R ![0,x.2.1.succ,d.succ,x.2.2.2.succ] -
        κ (x.1,x.2.2.1) * R ![0,x.2.1.succ,0,x.2.2.2.succ] +
        ∑ d, G (x.1,d,x.2.2.2) * R ![0,x.2.1.succ,x.2.2.1.succ,d.succ] -
        κ (x.1,x.2.2.2) * R ![0,x.2.1.succ,x.2.2.1.succ,0]) ≤
      arrayNorm D + (3 * arrayNorm κ + 2 * arrayNorm G) * arrayNorm R := by
  have hs {i j : Fin 3} (h : i.succ = j.succ) : i = j := Fin.succ_injective _ h
  let e₁ : I₄ ≃ (Fin 3 × Fin 3) × Fin 3 × Fin 3 :=
    ⟨fun x => ((x.1,x.2.2.1),x.2.1,x.2.2.2),fun x => (x.1.1,x.2.1,x.1.2,x.2.2),
      fun _ => rfl,fun _ => rfl⟩
  let e₂ : I₄ ≃ (Fin 3 × Fin 3) × Fin 3 × Fin 3 :=
    ⟨fun x => ((x.1,x.2.2.2),x.2.1,x.2.2.1),fun x => (x.1.1,x.2.1,x.2.2,x.1.2),
      fun _ => rfl,fun _ => rfl⟩
  let σ : (Fin 3 × Fin 3) × Fin 3 ≃ I₃ :=
    ⟨fun x => (x.1.1,x.2,x.1.2),fun x => ((x.1,x.2.2),x.2.1),fun _ => rfl,fun _ => rfl⟩
  have h₀ : arrayNorm (fun x : I₄ => D ![x.1.succ,0,x.2.1.succ,x.2.2.1.succ,x.2.2.2.succ]) ≤
      arrayNorm D := norm_restrict _ (fun x y h => Prod.ext (hs (congrFun h 0))
    (Prod.ext (hs (congrFun h 2)) (Prod.ext (hs (congrFun h 3)) (hs (congrFun h 4))))) D
  have h₁ : arrayNorm (fun x : I₄ => ∑ d, κ (x.1,d) *
      R ![d.succ,x.2.1.succ,x.2.2.1.succ,x.2.2.2.succ]) ≤ arrayNorm κ * arrayNorm R := by
    refine (arrayNorm_contract κ fun y : Fin 3 × I₃ =>
      R ![y.1.succ,y.2.1.succ,y.2.2.1.succ,y.2.2.2.succ]).trans ?_
    refine mul_le_mul_of_nonneg_left (norm_restrict _ (fun x y h => ?_) R) (arrayNorm_nonneg _)
    exact Prod.ext (hs (congrFun h 0)) (Prod.ext (hs (congrFun h 1))
      (Prod.ext (hs (congrFun h 2)) (hs (congrFun h 3))))
  have h₂ : arrayNorm (fun x : I₄ => ∑ d, G (x.1,d,x.2.2.1) *
      R ![0,x.2.1.succ,d.succ,x.2.2.2.succ]) ≤ arrayNorm G * arrayNorm R := by
    have h := arrayNorm_contract (G ∘ σ) fun y : Fin 3 × Fin 3 × Fin 3 =>
      R ![0,y.2.1.succ,y.1.succ,y.2.2.succ]
    rw [← arrayNorm_reindex e₁,arrayNorm_reindex σ] at h
    refine h.trans (mul_le_mul_of_nonneg_left (norm_restrict _ (fun x y h => ?_) R)
      (arrayNorm_nonneg _))
    exact Prod.ext (hs (congrFun h 2)) (Prod.ext (hs (congrFun h 1)) (hs (congrFun h 3)))
  have h₃ : arrayNorm (fun x : I₄ => κ (x.1,x.2.2.1) * R ![0,x.2.1.succ,0,x.2.2.2.succ]) ≤
      arrayNorm κ * arrayNorm R := by
    have h := arrayNorm_product κ fun y : Fin 3 × Fin 3 => R ![0,y.1.succ,0,y.2.succ]
    rw [← arrayNorm_reindex e₁] at h
    refine h.le.trans (mul_le_mul_of_nonneg_left (norm_restrict _ (fun x y h => ?_) R)
      (arrayNorm_nonneg _))
    exact Prod.ext (hs (congrFun h 1)) (hs (congrFun h 3))
  have h₄ : arrayNorm (fun x : I₄ => ∑ d, G (x.1,d,x.2.2.2) *
      R ![0,x.2.1.succ,x.2.2.1.succ,d.succ]) ≤ arrayNorm G * arrayNorm R := by
    have h := arrayNorm_contract (G ∘ σ) fun y : Fin 3 × Fin 3 × Fin 3 =>
      R ![0,y.2.1.succ,y.2.2.succ,y.1.succ]
    rw [← arrayNorm_reindex e₂,arrayNorm_reindex σ] at h
    refine h.trans (mul_le_mul_of_nonneg_left (norm_restrict _ (fun x y h => ?_) R)
      (arrayNorm_nonneg _))
    exact Prod.ext (hs (congrFun h 3)) (Prod.ext (hs (congrFun h 1)) (hs (congrFun h 2)))
  have h₅ : arrayNorm (fun x : I₄ => κ (x.1,x.2.2.2) * R ![0,x.2.1.succ,x.2.2.1.succ,0]) ≤
      arrayNorm κ * arrayNorm R := by
    have h := arrayNorm_product κ fun y : Fin 3 × Fin 3 => R ![0,y.1.succ,y.2.succ,0]
    rw [← arrayNorm_reindex e₂] at h
    refine h.le.trans (mul_le_mul_of_nonneg_left (norm_restrict _ (fun x y h => ?_) R)
      (arrayNorm_nonneg _))
    exact Prod.ext (hs (congrFun h 1)) (hs (congrFun h 2))
  refine (norm_six _ _ _ _ _ _).trans ?_
  linarith

end Arrays

section Length

open Observer (LorentzFrame)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] {g : BilinearField I M}

/-- The observer length of a curvature jet is the length of its array in an adapted frame. -/
theorem jet_observer (hg : IsLorentzian I g) {p : M} {T : TangentSpace I p}
    (ht : g p T T = -1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (TangentSpace I p)} {k : ι} (hb : LorentzFrame (g p).toBilinForm b k)
    (hT : b k = T) (j : ℕ) : hg.observerNorm ht (hg.toSmoothMetric.jetTensor j p) =
      arrayNorm fun J : Fin (4+j) → ι => hg.toSmoothMetric.jet j p fun i => b (J i) := by
  letI := tangent_finite I p
  refine Eq.trans (Real.sqrt_sq (Real.sqrt_nonneg _)).symm (congrArg Real.sqrt ?_)
  refine (hg.observerNorm_sq ht _).trans ((hg.observerSquared_ortho ht hb hT _).trans ?_)
  rw [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun J _ => congrArg (· ^ 2) ?_
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,SmoothMetric.jetTensor]
  erw [LinearEquiv.apply_symm_apply]
  rfl

end Length

namespace Leaf

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S" => 𝓘(ℝ, X)

variable {J : Time.Domain} (P : SlabMetric J) (r : J) {E : Fin 3 → TangentField X X}

/-- The vectors `(T,E_1,E_2,E_3)` at a point of the leaf. -/
def tuple (E : Fin 3 → TangentField X X) (x : X) : Fin 4 → TangentSpace A (slice r x) :=
  Fin.cons (T P (slice r x)) fun i => push r x (E i x)

theorem tuple_gram (hE : Frame (metric P r) E) (x : X) (i j : Fin 4) :
    P.field (slice r x) (tuple P r E x i) (tuple P r E x j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  have hs (j : Fin 3) : P.field (slice r x) (push r x (E j x)) (T P (slice r x)) = 0 :=
    (P.lorentzian.symm _ _ _).trans (push_normal P r x _)
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact (T_unit P _).trans (by simp)
  · exact (push_normal P r x _).trans (by simp [(Fin.succ_ne_zero j).symm])
  · exact (hs i).trans (by simp [Fin.succ_ne_zero i])
  · refine (push_pair P r x _ _).trans ((hE.orthonormal x i j).trans ?_)
    simp [Fin.succ_ne_zero i]

theorem tuple_independent (hE : Frame (metric P r) E) (x : X) :
    LinearIndependent ℝ (tuple P r E x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have he := congrArg (fun v => P.field (slice r x) v (tuple P r E x k)) hc
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,tuple_gram P r hE,smul_eq_mul,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero,
    _root_.zero_apply] at he
  by_cases hk : k = 0
  · simpa [hk] using he
  · simpa [hk] using he

/-- The adapted basis `(T,E_1,E_2,E_3)`. -/
def adapted (hE : Frame (metric P r) E) (x : X) : Basis (Fin 4) ℝ (TangentSpace A (slice r x)) :=
  letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  letI := tangent_finite A (slice r x)
  basisOfLinearIndependentOfCardEqFinrank (tuple_independent P r hE x)
    ((Fintype.card_fin 4).trans P.temporal.dimension.symm)

theorem adapted_apply (hE : Frame (metric P r) E) (x : X) (i : Fin 4) :
    adapted P r hE x i = tuple P r E x i := by
  letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  letI := tangent_finite A (slice r x)
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

theorem adapted_lorentz (hE : Frame (metric P r) E) (x : X) :
    Observer.LorentzFrame (P.field (slice r x)).toBilinForm (adapted P r hE x) 0 := fun i j => by
  change P.field (slice r x) (adapted P r hE x i) (adapted P r hE x j) = _
  rw [adapted_apply,adapted_apply,tuple_gram P r hE]

/-- The array of the curvature jets in the frame `(T,E)` has the observer length. -/
theorem curvatureLength_eq (hE : Frame (metric P r) E) (j : ℕ) (x : X) :
    letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    curvatureLength P r j x = arrayNorm fun K : Fin (4+j) → Fin 4 =>
      P.lorentzian.toSmoothMetric.jet j (slice r x) fun i => tuple P r E x (K i) := by
  letI : IsManifold A 1 (J × X) := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  refine (jet_observer P.lorentzian (T_unit P (slice r x)) (adapted_lorentz P r hE x)
    (adapted_apply P r hE x 0) j).trans ?_
  simp only [adapted_apply]

/-- The external one-form `F_ab(Y) = 𝐠(𝐑(T,Y)E_b,E_a)` on the leaf. -/
def curvatureSource (E : Fin 3 → TangentField X X) : Field X Mat₃ 1 :=
  covector fun x =>
    { toFun := fun v => Matrix.of fun a b => P.field (slice r x)
        (P.lorentzian.toSmoothMetric.mixed (slice r x) (T P (slice r x)) (push r x v)
          (push r x (E b x))) (push r x (E a x))
      map_add' := fun v w => by
        ext a b
        simp only [SmoothMetric.mixed,map_add,_root_.add_apply,Matrix.of_apply,Matrix.add_apply]
      map_smul' := fun c v => by
        ext a b
        simp only [SmoothMetric.mixed,map_smul,_root_.smul_apply,Matrix.of_apply,
          Matrix.smul_apply,RingHom.id_apply] }

theorem curvatureSource_apply (x : X) (v : Fin 1 → TangentSpace S x) (a b : Fin 3) :
    curvatureSource P r E x v a b = P.lorentzian.toSmoothMetric.four (slice r x)
      (T P (slice r x)) (push r x (v 0)) (push r x (E a x)) (push r x (E b x)) :=
  (P.lorentzian.toSmoothMetric.lower_mixed _ _ _ _).symm

/-- An orthonormal frame of the leaf as smooth fields on the product. -/
theorem frame_contDiff (hE : Frame (metric P r) E) (i : Fin 3) : ContDiff ℝ ∞ (E i : X → X) :=
  contDiffOn_univ.mp ((contMDiffOn_vectorSpace_iff_contDiffOn (V := fun x : X => E i x)).mp
    (hE.smooth i))

/-- The component of the curvature on fixed frame vectors. -/
theorem component_smooth (hE : Frame (metric P r) E) (j a b : Fin 3) :
    ContDiff ℝ ∞ fun x => P.lorentzian.toSmoothMetric.four (slice r x) (T P (slice r x))
      (push r x (E j x)) (push r x (E a x)) (push r x (E b x)) := by
  have hs (i : Fin 3) : SmoothField A (extend (J := J) (E i)) :=
    extend_smooth (frame_contDiff P r hE i)
  have h := restrict_smooth r (four_smooth P.lorentzian.toSmoothMetric transitions (T_smooth P)
    (hs j) (hs a) (hs b))
  simp only [extend_slice] at h
  exact h

theorem curvatureSource_smooth (hE : Frame (metric P r) E) : Smooth (curvatureSource P r E) := by
  refine covector_smooth_sum (fun k : Fin 3 × Fin 3 => Matrix.single k.1 k.2 (1:ℝ))
    (fun k x v => ∑ d, metric P r x v (E d x) *
      P.lorentzian.toSmoothMetric.four (slice r x) (T P (slice r x)) (push r x (E d x))
        (push r x (E k.1 x)) (push r x (E k.2 x))) (fun x v => ?_) fun k W ho Y hY => ?_
  · refine (matrix_sum _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg (· • Matrix.single k.1 k.2 (1:ℝ)) ?_
    refine (P.lorentzian.toSmoothMetric.lower_mixed _ _ _ _).symm.trans ?_
    conv_lhs => rw [hE.expand x v,map_sum]
    simp only [map_smul]
    exact (four_linear P.lorentzian.toSmoothMetric (slice r x) _ _ _ _ _ _).2.1
  · refine contMDiffOn_finsetSum fun d _ => ?_
    exact (pairing_smooth (riemannian P r) hY ((hE.smooth d).mono (subset_univ W))).mul
      (component_smooth P r hE d k.1 k.2).contMDiff.contMDiffOn

private theorem expand_sum (a b c d e f v : ℝ) :
    a + -b + v + (c - d) + (e - f) - v = a - b + c - d + e - f := by ring

/-- The derivative of the source on the frame: one curvature derivative and five products. -/
theorem source_derivative (hE : Frame (metric P r) E) (x : X) (i j a b : Fin 3) :
    let g := (riemannian P r).toSmoothMetric
    let R (u v w z : Fin 4) := P.lorentzian.toSmoothMetric.four (slice r x) (tuple P r E x u)
      (tuple P r E x v) (tuple P r E x w) (tuple P r E x z)
    let κ (i d : Fin 3) := k P r x ![E i x,E d x]
    let G (i d a : Fin 3) := rotational g E x ![E i x] d a
    cov g (curvatureSource P r E) x ![E i x,E j x] a b =
      P.lorentzian.toSmoothMetric.jet 1 (slice r x) ![tuple P r E x i.succ,tuple P r E x 0,
        tuple P r E x j.succ,tuple P r E x a.succ,tuple P r E x b.succ] -
        ∑ d, κ i d * R d.succ j.succ a.succ b.succ + ∑ d, G i d a * R 0 j.succ d.succ b.succ -
        κ i a * R 0 j.succ 0 b.succ + ∑ d, G i d b * R 0 j.succ a.succ d.succ -
        κ i b * R 0 j.succ a.succ 0 := by
  intro g R κ G
  let Q := P.lorentzian.toSmoothMetric
  let q := slice r x
  have hs (i : Fin 3) : SmoothField A (extend (J := J) (E i)) :=
    extend_smooth (frame_contDiff P r hE i)
  let F : J × X → ℝ := fun q => Q.four q (T P q) (extend (E j) q) (extend (E a) q) (extend (E b) q)
  have hF : SmoothScalar A F := four_smooth Q transitions (T_smooth P) (hs j) (hs a) (hs b)
  have h₁ : mvfderiv 𝓘(ℝ,X) (fun y => curvatureSource P r E y ![E j y] a b) x (E i x) =
      mvfderiv A F q (push r x (E i x)) := by
    have he : (fun y => curvatureSource P r E y ![E j y] a b) = F ∘ slice r := funext fun y => by
      rw [curvatureSource_apply]
      simp only [F,comp_apply,extend_slice]
      rfl
    have hd := (hF.mdifferentiable (slice r x)).hasMFDerivAt.comp x
      ((slice_smooth r).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [he]
    exact DFunLike.congr_fun hd.mfderiv (E i x)
  have hD (l : Fin 3) : Q.vectorDerivative (extend (E l)) q (push r x (E i x)) =
      push r x (nabla P r (E l) x (E i x)) - κ i l • T P q :=
    derivative_extend P r x (frame_contDiff P r hE l) (E i x)
  have hG (l : Fin 3) : nabla P r (E l) x (E i x) = ∑ d, G i d l • E d x :=
    hE.expand x (nabla P r (E l) x (E i x))
  have hκ : sharp P r x (E i x) = ∑ d, κ i d • E d x := by
    refine (hE.expand x (sharp P r x (E i x))).trans (Finset.sum_congr rfl fun d _ => ?_)
    exact congrArg (· • E d x) (sharp_pair P r x (E i x) (E d x))
  have hsum (c : Fin 3 → ℝ) : push r x (∑ d, c d • E d x) = ∑ d, c d • push r x (E d x) := by
    simp only [map_sum,map_smul]
  have hT : Q.vectorDerivative (T P) q (push r x (E i x)) = -∑ d, κ i d • push r x (E d x) := by
    refine (shape_push P r x (E i x)).trans (congrArg Neg.neg ?_)
    rw [hκ,hsum]
  have hE' (l : Fin 3) : Q.vectorDerivative (extend (E l)) q (push r x (E i x)) =
      ∑ d, G i d l • push r x (E d x) - κ i l • T P q := by
    rw [hD,hG,hsum]
  refine (cov_matrix (riemannian P r) (curvatureSource_smooth P r hE) (hE.smooth j) x
    (E i x) a b).trans ?_
  have h₂ : curvatureSource P r E x ![g.vectorDerivative (E j) x (E i x)] a b =
      Q.four q (T P q) (∑ d, G i d j • push r x (E d x)) (push r x (E a x)) (push r x (E b x)) := by
    rw [curvatureSource_apply,← hsum,← hG]
    rfl
  have h₃ : Q.four q (Q.vectorDerivative (T P) q (push r x (E i x))) (push r x (E j x))
      (push r x (E a x)) (push r x (E b x)) = -∑ d, κ i d * Q.four q (push r x (E d x))
        (push r x (E j x)) (push r x (E a x)) (push r x (E b x)) := by
    rw [hT,(four_sub Q q 0 _ 0 _ _ _).1,(four_linear Q q _ _ _ _ _ _).1]
  have h₄ : Q.four q (T P q) (Q.vectorDerivative (extend (E j)) q (push r x (E i x)))
      (push r x (E a x)) (push r x (E b x)) = Q.four q (T P q)
        (∑ d, G i d j • push r x (E d x)) (push r x (E a x)) (push r x (E b x)) := by
    rw [hE',(four_sub Q q _ _ _ _ _ _).2.1,four_self,mul_zero,sub_zero]
  have h₅ : Q.four q (T P q) (push r x (E j x)) (Q.vectorDerivative (extend (E a)) q
      (push r x (E i x))) (push r x (E b x)) = ∑ d, G i d a * Q.four q (T P q)
        (push r x (E j x)) (push r x (E d x)) (push r x (E b x)) -
      κ i a * Q.four q (T P q) (push r x (E j x)) (T P q) (push r x (E b x)) := by
    rw [hE',(four_sub Q q _ _ _ _ _ _).2.2.1,
      (four_linear Q q _ _ _ (T P q) (push r x (E j x)) _).2.2.1]
  have h₆ : Q.four q (T P q) (push r x (E j x)) (push r x (E a x)) (Q.vectorDerivative
      (extend (E b)) q (push r x (E i x))) = ∑ d, G i d b * Q.four q (T P q)
        (push r x (E j x)) (push r x (E a x)) (push r x (E d x)) -
      κ i b * Q.four q (T P q) (push r x (E j x)) (push r x (E a x)) (T P q) := by
    rw [hE',(four_sub Q q _ _ _ _ _ _).2.2.2,
      (four_linear Q q _ _ _ (T P q) (push r x (E j x)) _).2.2.2]
  have h₇ := four_product Q transitions (T_smooth P) (hs j) (hs a) (hs b) q (push r x (E i x))
  rw [extend_slice,extend_slice,extend_slice,h₃,h₄,h₅,h₆] at h₇
  have t₀ : tuple P r E x 0 = T P q := rfl
  have t₁ (i : Fin 3) : tuple P r E x i.succ = push r x (E i x) := rfl
  simp only [R,t₀,t₁]
  rw [h₁,h₂]
  exact (congrArg (· - _) h₇).trans (expand_sum _ _ _ _ _ _ _)

/-- The pointwise bounds for the source F and for `∇F`. -/
theorem curvature_source (hE : Frame (metric P r) E) (x : X) :
    let hg := riemannian P r
    length hg (curvatureSource P r E) x ≤ curvatureLength P r 0 x ∧
    length hg (cov hg.toSmoothMetric (curvatureSource P r E)) x ≤ curvatureLength P r 1 x +
      (3 * length hg (k P r) x + 2 * length hg (rotational hg.toSmoothMetric E) x) *
        curvatureLength P r 0 x := by
  intro hg
  have hb := hE.ortho x
  have hu (j : Fin 3) : hE.basis x j = E j x := hE.basis_apply x j
  let R (K : Fin 4 → Fin 4) : ℝ :=
    P.lorentzian.toSmoothMetric.jet 0 (slice r x) fun i => tuple P r E x (K i)
  let D (K : Fin 5 → Fin 4) : ℝ :=
    P.lorentzian.toSmoothMetric.jet 1 (slice r x) fun i => tuple P r E x (K i)
  let κ (y : Fin 3 × Fin 3) : ℝ := k P r x ![E y.1 x,E y.2 x]
  let G (y : Fin 3 × Fin 3 × Fin 3) : ℝ := rotational hg.toSmoothMetric E x ![E y.1 x] y.2.1 y.2.2
  have hR (a b c d : Fin 4) : P.lorentzian.toSmoothMetric.four (slice r x) (tuple P r E x a)
      (tuple P r E x b) (tuple P r E x c) (tuple P r E x d) = R ![a,b,c,d] := by
    refine congrArg (P.lorentzian.toSmoothMetric.jet 0 (slice r x)) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hD (a b c d e : Fin 4) : P.lorentzian.toSmoothMetric.jet 1 (slice r x)
      ![tuple P r E x a,tuple P r E x b,tuple P r E x c,tuple P r E x d,tuple P r E x e] =
        D ![a,b,c,d,e] := by
    refine congrArg (P.lorentzian.toSmoothMetric.jet 1 (slice r x)) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hκ : length hg (k P r) x = arrayNorm κ := by
    rw [array_two hg hb]
    simp only [hu]
    rfl
  have hG : length hg (rotational hg.toSmoothMetric E) x = arrayNorm G := by
    rw [matrix_one hg hb]
    simp only [hu]
    rfl
  rw [curvatureLength_eq P r hE,curvatureLength_eq P r hE,hκ,hG,matrix_one hg hb,matrix_two hg hb]
  constructor
  · have hφ : Injective fun y : Fin 3 × Fin 3 × Fin 3 =>
        (![0,y.1.succ,y.2.1.succ,y.2.2.succ] : Fin 4 → Fin 4) := fun y z h =>
      Prod.ext (Fin.succ_injective _ (congrFun h 1)) (Prod.ext
        (Fin.succ_injective _ (congrFun h 2)) (Fin.succ_injective _ (congrFun h 3)))
    refine le_trans (le_of_eq (congrArg arrayNorm (funext fun y => ?_)))
      (arrayNorm_injective hφ R)
    rw [hu,curvatureSource_apply]
    exact hR 0 y.1.succ y.2.1.succ y.2.2.succ
  · refine le_trans (le_of_eq (congrArg arrayNorm (funext fun y => ?_))) (curvature_array κ G R D)
    rw [hu,hu]
    refine (source_derivative P r hE x y.1 y.2.1 y.2.2.1 y.2.2.2).trans ?_
    simp only [hR]
    rw [hD]

end Leaf
end Curvature.Coulomb
