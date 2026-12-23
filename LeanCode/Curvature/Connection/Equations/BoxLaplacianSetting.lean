import Curvature.Connection.Classes.Uniform
import Curvature.Connection.Equations.BoxLaplacianList

/-!
# The wave commutator in an ordered Coulomb frame

Proposition `st:massless-baseline:box-Delta-prop`. The identity of the frame algebra is evaluated
on smooth functions. The coefficients of the remainder come from the product over all vacuum
Coulomb frames with a marked element. Hence they are fixed before the setting and the function.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

universe u v w

open Family

/-! ### Morphisms -/

namespace Hom

variable {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
    {E : FrameAlgebra B} {E' : FrameAlgebra B'} (φ : Hom E E')

theorem a (i : Fin 3) : φ.map (E.a i) = E'.a i := φ.A _ _ _
theorem q (l j : Fin 3) : φ.map (E.q l j) = E'.q l j := φ.A _ _ _
theorem R (i l : Fin 3) : φ.map (E.R i l) = E'.R i l :=
  (map_add φ.map _ _).trans (congrArg₂ (· + ·) (φ.k i l) (φ.q l i))
theorem br (j m l : Fin 3) : φ.map (E.br j m l) = E'.br j m l :=
  (map_sub φ.map _ _).trans (congrArg₂ (· - ·) (φ.r j l m) (φ.r m l j))
theorem two : φ.map (2:B) = 2 := map_ofNat φ.map 2

theorem kk : φ.map E.kk = E'.kk := by
  simp only [FrameAlgebra.kk,map_sum,map_pow,φ.k]

theorem shift (i : Fin 3) (f : B) : φ.map (E.shift i f) = E'.shift i (φ.map f) := by
  simp only [FrameAlgebra.shift,map_add,map_sum,map_mul,φ.a,φ.R,φ.T,φ.d]

theorem commCoeff (p : Fin 3) : φ.map (E.commCoeff p) = E'.commCoeff p := by
  simp only [FrameAlgebra.commCoeff,map_sub,map_sum,map_mul,φ.two,φ.a,φ.k,φ.r]

theorem evolutionRest (i j : Fin 3) : φ.map (E.evolutionRest i j) = E'.evolutionRest i j := by
  simp only [FrameAlgebra.evolutionRest,map_sub,map_add,map_neg,map_sum,map_mul,φ.a,φ.k,φ.r,φ.q]

theorem H_S (f : B) (m : Fin 3) : φ.map (E.H_S f m) = E'.H_S (φ.map f) m := by
  simp only [FrameAlgebra.H_S,map_sub,map_add,map_sum,map_mul,φ.d,φ.br,φ.β]

theorem boxRest (f : B) : φ.map (E.boxRest f) = E'.boxRest (φ.map f) := by
  simp only [FrameAlgebra.boxRest,map_sub,map_add,map_neg,map_sum,map_mul,φ.two,φ.evolutionRest,
    φ.k,φ.a,φ.R,φ.d,φ.T,φ.shift,φ.kk,φ.commCoeff,φ.H_S,φ.lap]

theorem boxTerm (f : B) (h : BoxIndex) :
    φ.map (E.boxTerm f h) = E'.boxTerm (φ.map f) h := by
  rcases h with ⟨h,⟨i,j⟩ | i⟩ | ⟨h,i | _⟩
  · exact (map_mul φ.map _ _).trans (congrArg₂ (· * ·) (φ.value _ h)
      ((φ.d i _).trans (congrArg _ (φ.d j f))))
  · exact (map_mul φ.map _ _).trans (congrArg₂ (· * ·) (φ.value _ h)
      ((φ.d i _).trans (congrArg _ (φ.T f))))
  · exact (map_mul φ.map _ _).trans (congrArg₂ (· * ·) (φ.value _ h) (φ.d i f))
  · exact (map_mul φ.map _ _).trans (congrArg₂ (· * ·) (φ.value _ h) (φ.T f))

end Hom

/-- One list of coefficients for all vacuum Coulomb frames and all elements. -/
theorem box_coefficients : ∃ c : BoxIndex → ℝ, ∀ (m : Model.{u}) (f : m.carrier),
    m.frame.boxRest f = ∑ h, c h • m.frame.boxTerm f h := by
  let F : ∀ p : Σ m : Model.{u}, m.carrier, p.1.carrier := fun p => p.2
  let G : ∀ p : Σ m : Model.{u}, m.carrier, FrameAlgebra p.1.carrier := fun p => p.1.frame
  obtain ⟨c,hc⟩ := FrameAlgebra.exists_coefficients ((FrameAlgebra.pi G).boxTerm F)
    (FrameAlgebra.boxRest_mem (.pi fun p => p.1.vacuum) (.pi fun p => p.1.coulomb) F)
  refine ⟨c,fun m f => ?_⟩
  exact ((FrameAlgebra.proj G ⟨m,f⟩).boxRest F).symm.trans ((hc ⟨m,f⟩).trans
    (Finset.sum_congr rfl fun h _ => congrArg (c h • ·) ((FrameAlgebra.proj G ⟨m,f⟩).boxTerm F h)))

/-! ### The setting -/

theorem ev_combination {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {α : Type*} [Fintype α] (c : α → ℝ)
    (x : α → smoothAlgebra I M) (y : α → ℝ) (z : M) (h : ∀ a, ev I z (x a) = y a) :
    ev I z (∑ a, c a • x a) = ∑ a, c a * y a := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,h]

namespace Setting

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The words `d_i d_j f` and `d_i T f`. -/
def secondWord (f : M → ℝ) (z : M) : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ
  | .inl p => C.d (fun y => C.d f y p.2) z p.1
  | .inr i => C.d (C.T f) z i

/-- The words `d_i f` and `T f`. -/
def firstWord (f : M → ℝ) (z : M) : Fin 3 ⊕ Unit → ℝ
  | .inl i => C.d f z i
  | .inr _ => C.T f z

/-- The products `𝒜²(d²f,dTf)` and `(𝒜(d𝒜,TA,Ta) + 𝒜³)(df,Tf)` with `𝒜 = (A,A₀)`. -/
def boxTerm (f : M → ℝ) (z : M) : BoxIndex → ℝ
  | .inl h => C.value (conn * conn) h.1 z * C.secondWord f z h.2
  | .inr h => C.value boxFamily h.1 z * C.firstWord f z h.2

theorem ev_dd (f : smoothAlgebra I M) (i j : Fin 3) (z : M) :
    ev I z (C.algebra.d i (C.algebra.d j f)) = C.d (fun y => C.d f.1 y j) z i := by
  rw [C.ev_d]
  exact congrArg (fun F => C.d F z i) (funext fun y => C.ev_d y j f)

theorem algebra_T (f : smoothAlgebra I M) : (C.algebra.T f).1 = C.T f.1 :=
  funext fun z => C.ev_T z f

theorem ev_boxTerm (f : smoothAlgebra I M) (h : BoxIndex) (z : M) :
    ev I z (C.algebra.boxTerm f h) = C.boxTerm f.1 z h := by
  rcases h with ⟨h,⟨i,j⟩ | i⟩ | ⟨h,i | _⟩ <;> refine (map_mul (ev I z) _ _).trans ?_
  · exact congrArg _ (C.ev_dd f i j z)
  · exact congrArg _ ((C.ev_d z i _).trans (congrArg (fun F => C.d F z i) (C.algebra_T f)))
  · exact congrArg _ (C.ev_d z i f)
  · exact congrArg _ (C.ev_T z f)

/-- The commutator with the principal terms in the order of the frame derivatives. -/
theorem wave_laplacian_identity (hv : C.metric.Vacuum) (F : smoothAlgebra I M) (z : M) :
    C.box (C.lap F.1) z - C.lap (C.box F.1) z =
      -(4 * ∑ i, ∑ j, C.k i j z * C.d (fun y => C.d (C.T F.1) y j) z i) -
        2 * ∑ i, ∑ j, C.electric i j z * C.d (fun y => C.d F.1 y j) z i -
        4 * ∑ i, C.a i z * C.d (C.T (C.T F.1)) z i -
        2 * (C.normSqK z + C.normSqA z) * C.T (C.T F.1) z -
        2 * ∑ i, C.T (C.a i) z * C.d (C.T F.1) z i + ev I z (C.algebra.boxRest F) := by
  have h := congrArg (ev I z) (FrameAlgebra.box_lap (C.algebra_vacuum hv) F)
  have ha (i : Fin 3) : (C.algebra.a i).1 = C.a i := funext fun q => C.ev_a q i
  have h₂ : ev I z (2 : smoothAlgebra I M) = 2 := map_ofNat (ev I z) 2
  have h₄ : ev I z (4 : smoothAlgebra I M) = 4 := map_ofNat (ev I z) 4
  have hl : (C.algebra.lap F).1 = C.lap F.1 := funext fun q => C.ev_lap q F
  have hb : (C.algebra.box F).1 = C.box F.1 := funext fun q => C.ev_box q F
  have he : ∑ i, ∑ j, C.electric j i z * C.d (fun y => C.d F.1 y j) z i =
      ∑ i, ∑ j, C.electric i j z * C.d (fun y => C.d F.1 y j) z i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [C.electric_symm]
  have hA : ∑ i, C.a i z ^ 2 = C.normSqA z := rfl
  simp only [map_add,map_sub,map_neg,map_mul,map_sum,map_pow,h₂,h₄,C.ev_box,C.ev_lap,C.ev_k,
    C.ev_dd,C.ev_el,C.ev_a,C.ev_kk,C.ev_d,C.ev_T,ha,C.algebra_T,hl,hb,he,hA] at h
  exact h

/-- The evaluation of a fixed combination of the products. -/
theorem ev_boxSum (c : BoxIndex → ℝ) (F : smoothAlgebra I M) (z : M) :
    ev I z (∑ h, c h • C.algebra.boxTerm F h) = ∑ h, c h * C.boxTerm F.1 z h :=
  ev_combination c _ _ z fun h => C.ev_boxTerm F h z

end Setting

/-- **Proposition** `st:massless-baseline:box-Delta-prop`. In a smooth maximal vacuum setting with
the Coulomb condition the commutator `[□,Δ]f` has the five ordered principal terms, and the
remainder is a real combination of the products `𝒜²(d²f,dTf)` and `(𝒜(d𝒜,TA,Ta) + 𝒜³)(df,Tf)`. The
list of products is finite, and its coefficients are chosen before the setting and the function. -/
theorem wave_laplacian_commutator : ∃ c : BoxIndex → ℝ,
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), C.metric.Vacuum → C.Coulomb → ∀ f : M → ℝ, SmoothScalar I f → ∀ z,
      operatorComm C.box C.lap f z =
        -(4 * ∑ i, ∑ j, C.k i j z * C.d (fun y => C.d (C.T f) y j) z i) -
          2 * ∑ i, ∑ j, C.electric i j z * C.d (fun y => C.d f y j) z i -
          4 * ∑ i, C.a i z * C.d (C.T (C.T f)) z i -
          2 * (C.normSqK z + C.normSqA z) * C.T (C.T f) z -
          2 * ∑ i, C.T (C.a i) z * C.d (C.T f) z i + ∑ h, c h * C.boxTerm f z h := by
  obtain ⟨c,hc⟩ := box_coefficients.{u}
  refine ⟨c,fun {E H M} _ _ _ _ _ _ {I} _ {g t} C hv hC f hf z => ?_⟩
  have h : C.algebra.boxRest ⟨f,hf⟩ = ∑ h, c h • C.algebra.boxTerm ⟨f,hf⟩ h :=
    hc (C.model hv hC) ⟨f,hf⟩
  rw [← C.ev_boxSum c ⟨f,hf⟩ z,← h]
  exact C.wave_laplacian_identity hv ⟨f,hf⟩ z

end Curvature.Connection
