import Curvature.Recovery.BoundedLists
import Curvature.Recovery.LapseWords

/-!
# Scalar generator families at order `m`

Definition `st:fd178-1:generators`. The entries of the fields form sets of scalar functions, and
`jets r S` collects the derivatives of the members of `S` along the spatial words of length `r`.
The family (Q) consists of the contracted products and the skew quadratic forms, where the words,
the mixed positions and the entry of the receiver are fixed through the sum. The family (T)
consists of the listed quadratic products and of the products of at least three factors of total
degree `m + 3` with at most one factor `d^h TA₀` or `d^h T²B`.
-/

open Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Mat Setting)
open LapseWords (dW)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ}

/-- The data of the definition: a Ricci flat maximal foliation with a Coulomb frame, a lapse
between `1/2` and `3/2` and an arbitrary smooth triple of matrices. -/
structure GeneratorData (C : Setting I g t) (B : Fin 3 → M → Mat) : Prop where
  vacuum : C.metric.Vacuum
  coulomb : C.Coulomb
  lapse_range : ∀ p, lapse I g t p ∈ Icc (1/2) (3/2)
  smooth : ∀ l α β, SmoothScalar I fun p => B l p α β

namespace Generators

variable (C : Setting I g t) (B : Fin 3 → M → Mat)

/-! ### Entries and their jets -/

/-- The scalar entries of the triple `B`. -/
def triple : Set (M → ℝ) := {f | ∃ l α β, f = fun p => B l p α β}

/-- The components `𝐑_{μναβ} = 𝓡(e_μ,e_ν,e_α,e_β)`. -/
def curvature : Set (M → ℝ) :=
  {f | ∃ μ ν α β, f = fun p => C.metric.four p (C.e μ p) (C.e ν p) (C.e α p) (C.e β p)}

/-- The derivatives `d_W u` of the members of `S` along the spatial words of length `r`. -/
def jets (r : ℕ) (S : Set (M → ℝ)) : Set (M → ℝ) :=
  {f | ∃ W : List (Fin 3), W.length = r ∧ ∃ u ∈ S, f = dW C W u}

/-! ### The family (Q) -/

/-- The contracted products `∑_j (d^r A_j)^α_β d_j (d^s Y)` with `Y` in `(A,dB,TB)`, `r + s = m`. -/
def contracted (m : ℕ) : Set (M → ℝ) :=
  {F | ∃ (V W : List (Fin 3)) (α β : Fin 4), V.length + W.length = m ∧
    ∃ y ∈ C.family .space ∪ C.dSet (triple B) ∪ C.TSet (triple B),
      F = fun p => ∑ j, dW C V (spatialEntry C α β j) p * C.d (dW C W y) p j}

/-- The quadratic forms `Q_ij(d^r W,d^s A)` with `W` in `(A,dB)`, `r + s = m - 1`. -/
def skew (m : ℕ) : Set (M → ℝ) :=
  {F | ∃ (V W : List (Fin 3)) (i j : Fin 3), V.length + W.length + 1 = m ∧
    ∃ x ∈ C.family .space ∪ C.dSet (triple B), ∃ y ∈ C.family .space,
      F = fun p => C.d (dW C V x) p i * C.d (dW C W y) p j -
        C.d (dW C V x) p j * C.d (dW C W y) p i}

/-- The generators (Q) at order `m`. -/
def contractions (m : ℕ) : Set (M → ℝ) := contracted C B m ∪ skew C B m

/-! ### The family (T) -/

/-- The quadratic products of (T). -/
def quadraticProducts (m : ℕ) : Set (M → ℝ) :=
  {f | ∃ r s, r + s = m ∧ f ∈
    jets C r (C.family .time) * jets C s (C.dSet (C.TSet (triple B)) ∪ C.TSet (C.family .space) ∪
      C.dSet (C.family .time) ∪ curvature C) ∪
    jets C r (C.family .accel) * jets C s (C.TSet (C.TSet (triple B))) ∪
    jets C r (C.family .space ∪ C.family .time ∪ C.dSet (triple B) ∪ C.TSet (triple B)) *
      jets C s (C.TSet (C.family .time)) ∪
    jets C r (C.family .space) * jets C (s + 1) (C.family .time)} ∪
  {f | ∃ r s, r + s + 1 = m ∧
    f ∈ jets C r (C.TSet (C.family .accel)) * jets C s (C.TSet (C.family .space))}

/-- The fields of the higher products: `A, A₀, TB, 𝐑, TA, TA₀, T²B, B`. -/
inductive Field
  | A | A₀ | TB | R | TA | TA₀ | TTB | B
  deriving DecidableEq

/-- The entries of a field. -/
def Field.entries : Field → Set (M → ℝ)
  | .A => C.family .space
  | .A₀ => C.family .time
  | .TB => C.TSet (triple B)
  | .R => curvature C
  | .TA => C.TSet (C.family .space)
  | .TA₀ => C.TSet (C.family .time)
  | .TTB => C.TSet (C.TSet (triple B))
  | .B => triple B

/-- The degree of the undifferentiated field. The degree of `d^h` of the field is larger by `h`. -/
def Field.degree : Field → ℕ
  | .A | .A₀ | .TB => 1
  | .R | .TA | .TA₀ | .TTB => 2
  | .B => 0

/-- The exceptional fields `TA₀` and `T²B`. -/
def Field.exceptional : Field → Bool
  | .TA₀ | .TTB => true
  | _ => false

/-- The products of at least three factors `d^h X` of total degree `m + 3` with at most one
exceptional factor. The field `B` occurs only with `h ≥ 1`. -/
def higherProducts (m : ℕ) : Set (M → ℝ) :=
  {f | ∃ L : List (Field × ℕ), 3 ≤ L.length ∧ (∀ x ∈ L, x.1 = .B → 1 ≤ x.2) ∧
    (L.map fun x => x.1.degree + x.2).sum = m + 3 ∧ (L.countP fun x => x.1.exceptional) ≤ 1 ∧
      f ∈ (L.map fun x => jets C x.2 (x.1.entries C B)).prod}

/-- The generators (T) at order `m`. -/
def productTerms (m : ℕ) : Set (M → ℝ) := quadraticProducts C B m ∪ higherProducts C B m

/-! ### The boosts of `A₀` and smoothness -/

/-- The entries of `a` are entries of `A₀`. -/
theorem accel_subset_time : C.family .accel ⊆ C.family .time := by
  rw [C.family_accel,C.family_time]
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,0,funext fun p => (C.temporal_boost i p).2.1⟩

/-- The entries of `Ta` are entries of `TA₀`. -/
theorem T_accel_subset : C.TSet (C.family .accel) ⊆ C.TSet (C.family .time) :=
  image_mono (accel_subset_time C)

section Smooth

variable {C B}

theorem jets_smooth {S : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u) (r : ℕ) :
    ∀ f ∈ jets C r S, SmoothScalar I f := by
  rintro _ ⟨W,-,u,hu,rfl⟩
  exact Connection.Words.composite_smooth (fun i => C.smooth i.succ) W (hS u hu)

theorem gradient_smooth {S : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u) :
    ∀ f ∈ C.dSet S, SmoothScalar I f := by
  rintro _ ⟨i,u,hu,rfl⟩
  exact (hS u hu).directional (C.smooth i.succ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mul_smooth {S S' : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u)
    (hS' : ∀ u ∈ S', SmoothScalar I u) : ∀ f ∈ S * S', SmoothScalar I f := by
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact (hS u hu).mul (hS' v hv)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem prod_smooth (L : List (Set (M → ℝ))) (hL : ∀ S ∈ L, ∀ u ∈ S, SmoothScalar I u) :
    ∀ f ∈ L.prod, SmoothScalar I f := by
  induction L with
  | nil =>
    rintro f hf
    rw [List.prod_nil,mem_one] at hf
    exact hf ▸ SmoothScalar.constant 1
  | cons S L ih =>
    rw [List.prod_cons]
    exact mul_smooth (hL S List.mem_cons_self) (ih fun S' h => hL S' (List.mem_cons_of_mem _ h))

variable (hB : ∀ l α β, SmoothScalar I fun p => B l p α β)
include hB

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem triple_smooth : ∀ f ∈ triple B, SmoothScalar I f := by
  rintro _ ⟨l,α,β,rfl⟩
  exact hB l α β

theorem entries_smooth (x : Field) : ∀ f ∈ x.entries C B, SmoothScalar I f := by
  have hT {S : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u) :
      ∀ f ∈ C.TSet S, SmoothScalar I f := by
    rintro _ ⟨u,hu,rfl⟩
    exact (hS u hu).directional (C.smooth 0)
  cases x with
  | A => exact (C.isFamily _).smooth
  | A₀ => exact (C.isFamily _).smooth
  | TB => exact hT (triple_smooth hB)
  | R =>
    rintro _ ⟨μ,ν,α,β,rfl⟩
    simp_rw [C.four_eq_F,Connection.lower,Matrix.of_apply]
    exact (SmoothScalar.constant _).mul (C.smooth_F μ ν α β)
  | TA => exact hT (C.isFamily _).smooth
  | TA₀ => exact hT (C.isFamily _).smooth
  | TTB => exact hT (hT (triple_smooth hB))
  | B => exact triple_smooth hB

/-- The generators (Q) are smooth. -/
theorem contractions_smooth (m : ℕ) : ∀ f ∈ contractions C B m, SmoothScalar I f := by
  have hA := entries_smooth (C := C) hB .A
  have hd := gradient_smooth (C := C) (triple_smooth hB)
  have hW {S : Set (M → ℝ)} (hS : ∀ u ∈ S, SmoothScalar I u) (W : List (Fin 3)) {u : M → ℝ}
      (hu : u ∈ S) : SmoothScalar I (dW C W u) := jets_smooth hS W.length _ ⟨W,rfl,u,hu,rfl⟩
  have hD {u : M → ℝ} (hu : SmoothScalar I u) (i : Fin 3) : SmoothScalar I fun p => C.d u p i :=
    hu.directional (C.smooth i.succ)
  rintro _ (⟨V,W,α,β,-,y,hy,rfl⟩|⟨V,W,i,j,-,x,hx,y,hy,rfl⟩)
  · have hy' : SmoothScalar I (dW C W y) :=
      hW (S := C.family .space ∪ C.dSet (triple B) ∪ C.TSet (triple B))
        (fun u hu => hu.elim (fun h => h.elim (hA u) (hd u)) (entries_smooth hB .TB u)) W hy
    exact SmoothScalar.sum _ fun j =>
      (hW hA V (spatialEntry_mem C α β j)).mul (hD hy' j)
  · have hx' : SmoothScalar I (dW C V x) := hW (S := C.family .space ∪ C.dSet (triple B))
      (fun u hu => hu.elim (hA u) (hd u)) V hx
    have hy' := hW hA W hy
    exact ((hD hx' i).mul (hD hy' j)).sub ((hD hx' j).mul (hD hy' i))

/-- The generators (T) are smooth. -/
theorem productTerms_smooth (m : ℕ) : ∀ f ∈ productTerms C B m, SmoothScalar I f := by
  have he := entries_smooth (C := C) hB
  have ha : ∀ f ∈ C.family .accel, SmoothScalar I f := (C.isFamily _).smooth
  have hTa : ∀ f ∈ C.TSet (C.family .accel), SmoothScalar I f :=
    fun f hf => he .TA₀ f (T_accel_subset C hf)
  rintro f ((⟨r,s,-,hf⟩|⟨r,s,-,hf⟩)|⟨L,-,-,-,-,hf⟩)
  · rcases hf with ((hf|hf)|hf)|hf
    · exact mul_smooth (jets_smooth (he .A₀) r) (jets_smooth (fun u hu => hu.elim (fun h => h.elim
        (fun h => h.elim (gradient_smooth (he .TB) u) (he .TA u))
        (gradient_smooth (he .A₀) u)) (he .R u)) s) f hf
    · exact mul_smooth (jets_smooth ha r) (jets_smooth (he .TTB) s) f hf
    · exact mul_smooth (jets_smooth (fun u hu => hu.elim (fun h => h.elim
        (fun h => h.elim (he .A u) (he .A₀ u)) (gradient_smooth (he .B) u)) (he .TB u)) r)
        (jets_smooth (he .TA₀) s) f hf
    · exact mul_smooth (jets_smooth (he .A) r) (jets_smooth (he .A₀) (s + 1)) f hf
  · exact mul_smooth (jets_smooth hTa r) (jets_smooth (he .TA) s) f hf
  · refine prod_smooth _ (fun S hS => ?_) f hf
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hS
    exact jets_smooth (he x.1) x.2

end Smooth

end Generators

end Curvature.Recovery
