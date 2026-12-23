import Curvature.Connection.Words.Leaf
import Curvature.Connection.Classes.Splits
import Curvature.Connection.Equations.Spatial

/-!
# The spatial commutator on every leaf

Lemma `st:remainder-flux:commutator`. The spatial frame of a setting restricts to every level, also
to a cap, with the intrinsic connection coefficients `r_l^p_m`. Smooth functions on the leaf form a
leaf algebra, whose Laplacian is the trace of the intrinsic Hessian. The exact commutator with one
frame derivative follows, and the commutator with a word is a sum with universal real coefficients
in the products of `Term.Orders`.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Words

universe u

/-! ### Leaves of a setting -/

section Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

include L in
/-- The bracket of two frame fields on a leaf, `[e_l,e_m] = c^p_{lm} e_p`. -/
theorem leaf_bracket (l m : Fin 3) {f : N → ℝ} (hf : SmoothScalar J f) (p : N) :
    operatorComm (D J (C.leafE J j l)) (D J (C.leafE J j m)) f p =
      ∑ q, (C.r l (j p) q m - C.r m (j p) q l) * D J (C.leafE J j q) f p := by
  have h : mvfderiv J f p (bracket (C.spatial L).toSmoothMetric (C.leafE J j l)
      (C.leafE J j m) p) = operatorComm (D J (C.leafE J j l)) (D J (C.leafE J j m)) f p :=
    bracket_action (C.spatial L).toSmoothMetric (C.smooth_leafE L l) (C.smooth_leafE L m) hf p
  rw [← h,bracket,C.leafDerivative_frame L,C.leafDerivative_frame L,map_sub,map_sum,map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_mul]
    rfl

/-- The smooth functions on a leaf with the restricted frame and rotation entries. -/
def leafAlgebra : LeafAlgebra (smoothAlgebra J N) where
  e i := derivation (C.smooth_leafE L i)
  r l p m := ⟨fun q => C.r l (j q) p m,(C.smooth_r l p m).comp L.extension⟩
  bracket l m f := ev_ext fun p => by
    simp only [map_sub,map_sum,map_mul]
    exact leaf_bracket C L l m f.2 p

/-- The scalar formula `Δf = e_l e_l f - β_l e_l f` for the trace of the intrinsic Hessian. -/
theorem laplacian_eq {f : N → ℝ} (hf : SmoothScalar J f) (p : N) : C.laplacian L f p =
    ∑ l, (D J (C.leafE J j l) (D J (C.leafE J j l) f) p -
      C.beta l (j p) * D J (C.leafE J j l) f p) := by
  have h (i : Fin 3) : hessian (C.spatial L).toSmoothMetric f p (C.leafE J j i p)
      (C.leafE J j i p) = D J (C.leafE J j i) (D J (C.leafE J j i) f) p -
        ∑ l, C.r i (j p) l i * D J (C.leafE J j l) f p := by
    rw [hessian_apply _ hf (C.smooth_leafE L i),C.leafDerivative_frame L,map_sum]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul]
    rfl
  simp only [Setting.laplacian,h,Finset.sum_sub_distrib,Setting.beta,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i l => C.r i (j p) l i * D J (C.leafE J j l) f p)]

theorem ev_lap (f : smoothAlgebra J N) (p : N) :
    ev J p ((leafAlgebra C L).lap f) = C.laplacian L f.1 p := by
  rw [laplacian_eq C L f.2,LeafAlgebra.lap,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sub,map_mul,LeafAlgebra.β,map_sum]
  rfl

theorem lap_val (f : smoothAlgebra J N) : ((leafAlgebra C L).lap f).1 = C.laplacian L f.1 :=
  funext (ev_lap C L f)

/-- The Laplacian maps smooth functions on the leaf to smooth functions. -/
theorem laplacian_smooth {f : N → ℝ} (hf : SmoothScalar J f) : SmoothScalar J (C.laplacian L f) :=
  lap_val C L ⟨f,hf⟩ ▸ ((leafAlgebra C L).lap ⟨f,hf⟩).2

/-- **Lemma `st:remainder-flux:commutator`, the identity.** Here `bracketEntry l m q` is
`c^q_{lm} = r_l^q_m - r_m^q_l`. All coefficients are restricted to the leaf before they are
differentiated. -/
theorem leaf_commutator {f : N → ℝ} (hf : SmoothScalar J f) (m : Fin 3) (p : N) :
    operatorComm (C.laplacian L) (D J (C.leafE J j m)) f p =
      ∑ l, ∑ q, (D J (C.leafE J j l) (fun x => C.bracketEntry l m q (j x)) p *
          D J (C.leafE J j q) f p +
        C.bracketEntry l m q (j p) * (D J (C.leafE J j l) (D J (C.leafE J j q) f) p +
          D J (C.leafE J j q) (D J (C.leafE J j l) f) p)) +
      ∑ l, D J (C.leafE J j m) (fun x => C.beta l (j x)) p * D J (C.leafE J j l) f p +
      ∑ l, ∑ q, C.beta l (j p) * C.bracketEntry m l q (j p) * D J (C.leafE J j q) f p := by
  have h := congrArg (ev J p) ((leafAlgebra C L).lap_commutator m ⟨f,hf⟩)
  have hβ (l : Fin 3) : ((leafAlgebra C L).β l).1 = fun x => C.beta l (j x) :=
    funext fun x => by
      rw [← ev_apply,LeafAlgebra.β,map_sum]
      rfl
  have h₁ : ev J p ((leafAlgebra C L).lap ((leafAlgebra C L).e m ⟨f,hf⟩) -
      (leafAlgebra C L).e m ((leafAlgebra C L).lap ⟨f,hf⟩)) =
        operatorComm (C.laplacian L) (D J (C.leafE J j m)) f p := by
    rw [map_sub,ev_lap]
    refine congrArg₂ (· - ·) rfl ?_
    change D J (C.leafE J j m) ((leafAlgebra C L).lap ⟨f,hf⟩).1 p = _
    rw [lap_val]
  rw [h₁] at h
  rw [h]
  simp only [map_add,map_sum,map_mul]
  have h₂ (l : Fin 3) : ev J p ((leafAlgebra C L).e m ((leafAlgebra C L).β l)) =
      D J (C.leafE J j m) (fun x => C.beta l (j x)) p := by
    rw [← hβ]
    rfl
  have h₃ (l : Fin 3) : ev J p ((leafAlgebra C L).β l) = C.beta l (j p) :=
    congrFun (hβ l) p
  simp only [h₂,h₃]
  rfl

/-- The value of a formal product on the leaf. All derivatives are taken on the leaf. -/
def leafValue (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (f : N → ℝ) : Term → N → ℝ
  | .one R a S => fun p => composite J (C.leafE J j) R (fun q => C.r a.1 (j q) a.2.1 a.2.2) p *
      composite J (C.leafE J j) S f p
  | .two R₁ a R₂ b S => fun p =>
      composite J (C.leafE J j) R₁ (fun q => C.r a.1 (j q) a.2.1 a.2.2) p *
        composite J (C.leafE J j) R₂ (fun q => C.r b.1 (j q) b.2.1 b.2.2) p *
          composite J (C.leafE J j) S f p

theorem word_leaf (W : List (Fin 3)) (x : smoothAlgebra J N) :
    (word (leafAlgebra C L).e W x).1 = composite J (C.leafE J j) W x.1 := by
  have he : (leafAlgebra C L).e = fun i => derivation (C.smooth_leafE L i) := rfl
  rw [he]
  exact word_composite (C.smooth_leafE L) W x

theorem ev_value (f : smoothAlgebra J N) (a : Term) (p : N) :
    ev J p ((leafAlgebra C L).value f a) = leafValue C J j f.1 a p := by
  have h (W : List (Fin 3)) (x : smoothAlgebra J N) : ev J p (word (leafAlgebra C L).e W x) =
      composite J (C.leafE J j) W x.1 p := congrFun (word_leaf C L W x) p
  cases a with
  | one R a S => rw [LeafAlgebra.value,map_mul,h,h]; rfl
  | two R₁ a R₂ b S => rw [LeafAlgebra.value,map_mul,map_mul,h,h,h]; rfl

include L in
/-- Words of the leaf frame act on restrictions as words of the spatial frame. -/
theorem composite_restrict (W : List (Fin 3)) {f : M → ℝ} (hf : SmoothScalar I f) (p : N) :
    composite J (C.leafE J j) W (f ∘ j) p = composite I (fun i => C.e i.succ) W f (j p) := by
  induction W generalizing p with
  | nil => rfl
  | cons i W ih =>
    rw [composite_cons,composite_cons,show composite J (C.leafE J j) W (f ∘ j) =
      composite I (fun i => C.e i.succ) W f ∘ j from funext ih]
    have hs : SmoothScalar I (composite I (fun i : Fin 3 => C.e i.succ) W f) :=
      composite_smooth (e := fun i : Fin 3 => C.e i.succ) (fun i => C.smooth i.succ) W hf
    exact C.leaf_directional L hs i p

end Leaf

/-! ### Universal expansion for words -/

/-- **Lemma `st:remainder-flux:commutator`, the expansion.** For each word `W` there are finitely
many real coefficients `c`, fixed before the spacetime, the frame, the leaf and the function, that
express `[Δ,d_W]f` through the products of `Term.Orders W.length`. The entries of `A` in these
products are the rotation entries. For the empty word both sides vanish. -/
theorem leaf_word_commutator (W : List (Fin 3)) : ∃ c : Term →₀ ℝ,
    (∀ a ∈ c.support, a.Orders W.length) ∧
    ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
      {t : M → ℝ} (C : Setting I g t) {K : Type*} {N : Type u} [TopologicalSpace K]
      [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ Harmonic.X K}
      [IsManifold J ∞ N] {s : ℝ} {j : N → M} (L : Level I J t s j) {f : N → ℝ},
      SmoothScalar J f → ∀ p : N,
        operatorComm (C.laplacian L) (composite J (C.leafE J j) W) f p =
          c.sum fun a b => b * leafValue C J j f a p := by
  obtain ⟨c,hc,h⟩ := universal_commutator.{u} W
  refine ⟨c,hc,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C K N _ _ _ J _ s j L f hf p
  have h₁ := congrArg (ev J p) (h (leafAlgebra C L) ⟨f,hf⟩)
  have h₂ : ev J p (word (leafAlgebra C L).e W ((leafAlgebra C L).lap ⟨f,hf⟩)) =
      composite J (C.leafE J j) W (C.laplacian L f) p := by
    rw [← lap_val C L ⟨f,hf⟩]
    exact congrFun (word_leaf C L W _) p
  rw [map_sub,ev_lap,word_leaf,h₂,Finsupp.sum,map_sum] at h₁
  refine h₁.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul,ev_value]
  rfl

section First

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)
variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M)

/-- The class `A d²f + (dA + A²) df` on a leaf. Its generators are listed in
`Term.orders_single`. -/
def firstClass (f : N → ℝ) : Submodule ℝ (N → ℝ) :=
  Submodule.span ℝ (leafValue C J j f '' {a | a.Orders 1})

/-- The class `R df`, where `R` is the family of all entries of the curvature matrices. -/
def curvatureClass (f : N → ℝ) : Submodule ℝ (N → ℝ) := Submodule.span ℝ
  {u | ∃ μ ν α β k, u = fun p => C.F μ ν (j p) α β * D J (C.leafE J j k) f p}

variable {J j} [IsManifold J ∞ N] {s : ℝ} (L : Level I J t s j)

/-- **Lemma `st:remainder-flux:commutator`, the classes for one derivative**,
`[Δ,d]f ∈ A d²f + (dA + A²) df ⊂ A d²f + (dA + R + A²) df`. -/
theorem leaf_first_order {f : N → ℝ} (hf : SmoothScalar J f) (m : Fin 3) :
    operatorComm (C.laplacian L) (D J (C.leafE J j m)) f ∈ firstClass C J j f ∧
      firstClass C J j f ≤ firstClass C J j f ⊔ curvatureClass C J j f := by
  refine ⟨?_,le_sup_left⟩
  obtain ⟨c,hc,h⟩ := leaf_word_commutator [m]
  have he : operatorComm (C.laplacian L) (D J (C.leafE J j m)) f =
      ∑ a ∈ c.support, c a • leafValue C J j f a := funext fun p => by
    rw [Finset.sum_apply]
    exact h C L hf p
  rw [he]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,hc a ha,rfl⟩)

end First

/-! ### Functions on the spacetime -/

section Frame

variable {B : Type u} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The spatial derivations and rotation entries of a frame algebra. -/
def ofFrame : LeafAlgebra B where
  e := E.d
  r := E.r
  bracket l m f := sub_eq_of_eq_add' (E.space_space l m f)

theorem ofFrame_lap (f : B) : (ofFrame E).lap f = E.lap f := by
  rw [FrameAlgebra.lap,FrameAlgebra.div,LeafAlgebra.lap,Finset.sum_sub_distrib]
  rfl

/-- The same expansion for functions on the spacetime and their spatial frame derivatives. -/
theorem frame_word_commutator (W : List (Fin 3)) : ∃ c : Term →₀ ℝ,
    (∀ a ∈ c.support, a.Orders W.length) ∧
    ∀ {B : Type u} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B) (f : B),
      E.lap (word E.d W f) - word E.d W (E.lap f) =
        c.sum fun a b => b • (ofFrame E).value f a := by
  obtain ⟨c,hc,h⟩ := universal_commutator.{u} W
  refine ⟨c,hc,fun E f => ?_⟩
  rw [← h (ofFrame E) f,ofFrame_lap,ofFrame_lap]
  rfl

end Frame

end Curvature.Connection.Words
