import Curvature.Connection.Classes.Family
import Curvature.Connection.Classes.Operations
import Curvature.Connection.Equations.Current

/-!
# Polynomial classes of a setting

Definition `st:connection:classes`. Families are finite sets of smooth real
functions on the spacetime, with union, pointwise products and frame
derivatives. The coefficients form the subalgebra of Laurent polynomials in
the lapse. Including the second fundamental form as further generators
changes each generator by a sign only, so it changes no span.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- Laurent polynomials in the lapse among all real functions. -/
def laurent : Subalgebra ℝ (M → ℝ) := C.algebra.laurent.map (smoothAlgebra I M).val

theorem lapse_zpow (r : ℤ) (p : M) :
    ev I p ((C.algebra.n ^ r : (smoothAlgebra I M)ˣ) : smoothAlgebra I M) = lapse I g t p ^ r := by
  have h : Units.map (ev I p : smoothAlgebra I M →* ℝ) (C.algebra.n ^ r) =
      Units.map (ev I p : smoothAlgebra I M →* ℝ) C.algebra.n ^ r := map_zpow _ _ _
  have h' := congrArg Units.val h
  rw [Units.val_zpow_eq_zpow_val] at h'
  exact h'

/-- The coefficients are exactly the functions `∑ c r * n ^ r`. -/
theorem mem_laurent_iff {f : M → ℝ} : f ∈ C.laurent ↔ ∃ (N : ℕ) (c : ℤ → ℝ),
    ∀ p, f p = ∑ r ∈ Finset.Icc (-(N : ℤ)) N, c r * lapse I g t p ^ r := by
  have he (N : ℕ) (c : ℤ → ℝ) (p : M) : ev I p (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
      c r • ((C.algebra.n ^ r : (smoothAlgebra I M)ˣ) : smoothAlgebra I M)) =
        ∑ r ∈ Finset.Icc (-(N : ℤ)) N, c r * lapse I g t p ^ r := by
    simp only [map_sum, map_smul, C.lapse_zpow, smul_eq_mul]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨N, c, rfl⟩ := C.algebra.mem_laurent_iff.mp hb
    exact ⟨N, c, he N c⟩
  · rintro ⟨N, c, h⟩
    exact ⟨_, C.algebra.mem_laurent_iff.mpr ⟨N, c, rfl⟩,
      funext fun p => (he N c p).trans (h p).symm⟩

theorem laurent_smooth {f : M → ℝ} (hf : f ∈ C.laurent) : SmoothScalar I f := by
  obtain ⟨b, -, rfl⟩ := hf
  exact b.2

/-- A family is a finite set of smooth real functions. -/
structure IsFamily (I : ModelWithCorners ℝ E H) (S : Set (M → ℝ)) : Prop where
  finite : S.Finite
  smooth : ∀ u ∈ S, SmoothScalar I u

/-- All spatial frame derivatives of the members of a family. -/
def dSet (S : Set (M → ℝ)) : Set (M → ℝ) := {f | ∃ i, ∃ u ∈ S, (fun p => C.d u p i) = f}
/-- The normal derivatives of the members of a family. -/
def TSet (S : Set (M → ℝ)) : Set (M → ℝ) := C.T '' S

section Closure

variable {S S' : Set (M → ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem IsFamily.union (h : IsFamily I S) (h' : IsFamily I S') : IsFamily I (S ∪ S') :=
  ⟨h.finite.union h'.finite, fun u hu => hu.elim (h.smooth u) (h'.smooth u)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem IsFamily.mul (h : IsFamily I S) (h' : IsFamily I S') : IsFamily I (S * S') := by
  refine ⟨h.finite.mul h'.finite, ?_⟩
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact (h.smooth u hu).mul (h'.smooth v hv)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem IsFamily.pow (h : IsFamily I S) (n : ℕ) : IsFamily I (S ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨Set.finite_one, fun u hu => by rw [Set.mem_one.mp hu]; exact SmoothScalar.constant 1⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem IsFamily.d (h : IsFamily I S) : IsFamily I (C.dSet S) := by
  constructor
  · have he : C.dSet S = ⋃ i : Fin 3, (fun u : M → ℝ => fun p => C.d u p i) '' S := by
      ext f
      simp only [dSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
    rw [he]
    exact Set.finite_iUnion fun i => h.finite.image _
  · rintro _ ⟨i, u, hu, rfl⟩
    exact (h.smooth u hu).directional (C.smooth i.succ)

theorem IsFamily.T (h : IsFamily I S) : IsFamily I (C.TSet S) := by
  refine ⟨h.finite.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (h.smooth u hu).directional (C.smooth 0)

end Closure

/-- The function attached to an index of a family. -/
def value (S : Family) (h : S.Index) : M → ℝ := (C.algebra.value S h).1

/-- The set of functions of a family. -/
def family (S : Family) : Set (M → ℝ) := Set.range (C.value S)

theorem isFamily (S : Family) : IsFamily I (C.family S) :=
  ⟨Set.finite_range _, by rintro _ ⟨h, rfl⟩; exact (C.algebra.value S h).2⟩

theorem family_image (S : Family) :
    C.family S = (smoothAlgebra I M).val '' C.algebra.family S := Set.range_comp _ _

theorem family_space : C.family .space = {f | ∃ i α β, (fun p => C.A (Fin.succ i) p α β) = f} := by
  ext f
  exact ⟨fun ⟨h, e⟩ => ⟨h.1, h.2.1, h.2.2, e⟩, fun ⟨i, α, β, e⟩ => ⟨(i, α, β), e⟩⟩

theorem family_time : C.family .time = {f | ∃ α β, (fun p => C.A 0 p α β) = f} := by
  ext f
  exact ⟨fun ⟨h, e⟩ => ⟨h.1, h.2, e⟩, fun ⟨α, β, e⟩ => ⟨(α, β), e⟩⟩

theorem family_accel : C.family .accel = {f | ∃ i, C.a i = f} := by
  have h (i : Fin 3) : C.value .accel i = C.a i := funext fun p => C.ev_a p i
  ext f
  exact ⟨fun ⟨i, e⟩ => ⟨i, (h i).symm.trans e⟩, fun ⟨i, e⟩ => ⟨i, (h i).trans e⟩⟩

theorem family_curv :
    C.family .curv = {f | ∃ μ ν α β, (fun p => C.F μ ν p α β) = f} := by
  have h (μ ν α β : Fin 4) : C.value .curv (μ, ν, α, β) = fun p => C.F μ ν p α β :=
    funext fun p => congrArg (fun U : Mat => U α β) (C.evm_F (p := p) μ ν)
  ext f
  exact ⟨fun ⟨x, e⟩ => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, (h ..).symm.trans e⟩,
    fun ⟨μ, ν, α, β, e⟩ => ⟨(μ, ν, α, β), (h ..).trans e⟩⟩

theorem family_lapse :
    C.family .lapse = {f | ∃ i, (fun p => C.d (C.T (lapse I g t)) p i) = f} := rfl

theorem family_union (S S' : Family) : C.family (S + S') = C.family S ∪ C.family S' := by
  rw [C.family_image, C.algebra.family_union, Set.image_union, ← C.family_image, ← C.family_image]

theorem family_prod (S S' : Family) : C.family (S * S') = C.family S * C.family S' := by
  rw [C.family_image, C.algebra.family_prod, Set.image_mul, ← C.family_image, ← C.family_image]

theorem family_d (S : Family) : C.family S.d = C.dSet (C.family S) := by
  ext f
  exact ⟨fun ⟨h, e⟩ => ⟨h.1, _, ⟨h.2, rfl⟩, e⟩, fun ⟨i, _, ⟨h, rfl⟩, e⟩ => ⟨(i, h), e⟩⟩

theorem family_T (S : Family) : C.family S.T = C.TSet (C.family S) := by
  ext f
  exact ⟨fun ⟨h, e⟩ => ⟨_, ⟨h, rfl⟩, e⟩, fun ⟨_, ⟨h, rfl⟩, e⟩ => ⟨h, e⟩⟩

/-- The class of a family over a coefficient ring. -/
def cls (K : Type*) [CommRing K] [Algebra K (M → ℝ)] (S : Family) : Submodule K (M → ℝ) :=
  Submodule.span K (C.family S)

omit [TopologicalSpace M] in
/-- Members of a class have finite representations with coefficients in the
chosen ring. -/
theorem mem_span_iff {K : Type*} [CommRing K] [Algebra K (M → ℝ)] {S : Set (M → ℝ)}
    {f : M → ℝ} : f ∈ Submodule.span K S ↔
      ∃ (N : ℕ) (b : Fin N → K) (u : Fin N → S), ∑ h, b h • (u h : M → ℝ) = f :=
  Submodule.mem_span_set'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smooth_real {S : Set (M → ℝ)} (hS : IsFamily I S) {f : M → ℝ}
    (hf : f ∈ Submodule.span ℝ S) : SmoothScalar I f :=
  (Submodule.span_le (p := (smoothAlgebra I M).toSubmodule)).mpr hS.smooth hf

theorem smooth_laurent {S : Set (M → ℝ)} (hS : IsFamily I S) {f : M → ℝ}
    (hf : f ∈ Submodule.span C.laurent S) : SmoothScalar I f := by
  induction hf using Submodule.span_induction with
  | mem u hu => exact hS.smooth u hu
  | zero => exact SmoothScalar.constant 0
  | add u v _ _ hu hv => exact hu.add hv
  | smul b u _ hu => exact (C.laurent_smooth b.2).mul hu

/-- A class of the frame algebra has the same members as smooth functions. -/
theorem cls_real {S : Family} {x : smoothAlgebra I M} (hx : x ∈ C.algebra.cls ℝ S) :
    x.1 ∈ C.cls ℝ S := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact Submodule.subset_span ⟨h, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul b u _ hu => exact Submodule.smul_mem _ b hu

theorem cls_laurent {S : Family} {x : smoothAlgebra I M}
    (hx : x ∈ C.algebra.cls C.algebra.laurent S) : x.1 ∈ C.cls C.laurent S := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨h, rfl⟩ := hu
    exact Submodule.subset_span ⟨h, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul b u _ hu => exact Submodule.smul_mem _ (⟨b.1.1, b.1, b.2, rfl⟩ : C.laurent) hu

/-- A source in exterior derivatives of a family. -/
def ExteriorSource (S : Set (M → ℝ)) (f : M → ℝ) : Prop :=
  ∃ v : Fin 3 → M → ℝ, (∀ i, v i ∈ Submodule.span C.laurent S) ∧
    f = fun p => ∑ i, C.d (v i) p i

/-- Entries of the second fundamental form as further generators. -/
def kSet : Set (M → ℝ) := {f | ∃ i j, C.k i j = f}

/-- The functions of a formal family when the spatial components are
replaced by another set of generators. -/
def interp (S₀ : Set (M → ℝ)) : Family → Set (M → ℝ)
  | .space => S₀
  | .union S S' => interp S₀ S ∪ interp S₀ S'
  | .prod S S' => interp S₀ S * interp S₀ S'
  | .d S => C.dSet (interp S₀ S)
  | .T S => C.TSet (interp S₀ S)
  | S => C.family S

theorem interp_family (S : Family) : C.interp (C.family .space) S = C.family S := by
  induction S with
  | union S S' h h' => exact (congrArg₂ (· ∪ ·) h h').trans (C.family_union S S').symm
  | prod S S' h h' => exact (congrArg₂ (· * ·) h h').trans (C.family_prod S S').symm
  | d S h => exact (congrArg C.dSet h).trans (C.family_d S).symm
  | T S h => exact (congrArg C.TSet h).trans (C.family_T S).symm
  | _ => rfl

/-- Every generator occurs in the other set up to a sign. -/
def SignedSubset (S S' : Set (M → ℝ)) : Prop := ∀ u ∈ S, u ∈ S' ∨ -u ∈ S'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem SignedSubset.span {K : Type*} [CommRing K] [Algebra K (M → ℝ)] {S S' : Set (M → ℝ)}
    (h : SignedSubset S S') : Submodule.span K S ≤ Submodule.span K S' :=
  Submodule.span_le.mpr fun u hu => (h u hu).elim (fun h => Submodule.subset_span h)
    fun h => neg_mem_iff.mp (Submodule.subset_span h)

theorem T_neg (u : M → ℝ) : C.T (-u) = -C.T u := by
  funext p
  change mvfderiv I (fun q => -u q) p (C.e 0 p) = _
  rw [mvfderiv_fun_neg, neg_apply]
  rfl

theorem d_neg (u : M → ℝ) (i : Fin 3) : (fun p => C.d (-u) p i) = -fun p => C.d u p i := by
  funext p
  change mvfderiv I (fun q => -u q) p (C.e i.succ p) = _
  rw [mvfderiv_fun_neg, neg_apply]
  rfl

theorem interp_signed {S₀ S₁ : Set (M → ℝ)} (h : SignedSubset S₀ S₁) (S : Family) :
    SignedSubset (C.interp S₀ S) (C.interp S₁ S) := by
  induction S with
  | space => exact h
  | union S S' h h' =>
    rintro u (hu | hu)
    · exact (h u hu).imp .inl .inl
    · exact (h' u hu).imp .inr .inr
  | prod S S' h h' =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rcases h u hu with hu | hu <;> rcases h' v hv with hv | hv
    · exact .inl ⟨u, hu, v, hv, rfl⟩
    · exact .inr ⟨u, hu, -v, hv, mul_neg u v⟩
    · exact .inr ⟨-u, hu, v, hv, neg_mul u v⟩
    · exact .inl ⟨-u, hu, -v, hv, neg_mul_neg u v⟩
  | d S h =>
    rintro _ ⟨i, u, hu, rfl⟩
    exact (h u hu).imp (fun h => ⟨i, u, h, rfl⟩) fun h => ⟨i, -u, h, C.d_neg u i⟩
  | T S h =>
    rintro _ ⟨u, hu, rfl⟩
    exact (h u hu).imp (fun h => ⟨u, h, rfl⟩) fun h => ⟨-u, h, C.T_neg u⟩
  | _ => exact fun u hu => .inl hu

/-- Including the second fundamental form in the spatial generators does not
change the class of any family expression. -/
theorem span_with_k {K : Type*} [CommRing K] [Algebra K (M → ℝ)] (S : Family) :
    Submodule.span K (C.interp (C.family .space ∪ C.kSet) S) = C.cls K S := by
  rw [cls, ← C.interp_family S]
  refine le_antisymm (C.interp_signed ?_ S).span
    (C.interp_signed (fun u hu => .inl (.inl hu)) S).span
  rintro u (hu | ⟨i, j, rfl⟩)
  · exact .inl hu
  · refine .inr ?_
    rw [C.family_space]
    exact ⟨i, j.succ, 0, funext fun p => (C.spatial_boost i j p).2.1⟩

end Curvature.Connection.Setting
