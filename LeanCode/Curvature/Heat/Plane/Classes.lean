import Curvature.Heat.Plane.Metric

/-!
# Section classes in Borel orthonormal coordinates

For Definition 22.10(3) (`st:heat-a:plane`), use actual `Lp` classes
of the coordinate vectors. The same encoding works for every exponent
and in particular at infinity. Equality amounts precisely to a.e.
equality in the original fibres. The same representative can therefore
be used to impose membership for several exponents.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Heat.Plane

/-- Linear coordinates on each fibre. In both applications the length
in the fixed target will be the geometric length. -/
structure Coordinates (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] where
  iso : ∀ x, V x ≃ₗ[ℂ] Z

namespace Coordinates

variable {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (C : Coordinates V Z) {μ : Measure X} {p : ℝ≥0∞}
    {s t : ∀ x, V x}

def encode : (∀ x, V x) ≃ₗ[ℂ] (X → Z) where
  toFun s x := C.iso x (s x)
  invFun f x := (C.iso x).symm (f x)
  left_inv _ := funext fun _ => LinearEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => LinearEquiv.apply_symm_apply _ _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem ae_iff : C.encode s =ᵐ[μ] C.encode t ↔ ∀ᵐ x ∂μ, s x = t x :=
  ⟨fun h => h.mono fun x hx => (C.iso x).injective hx,
    fun h => h.mono fun x hx => congrArg (C.iso x) hx⟩

variable [MeasurableSpace Z]

/-- Membership of a Borel representative. -/
def Mem (p : ℝ≥0∞) (μ : Measure X) (s : ∀ x, V x) : Prop :=
  Measurable (C.encode s) ∧ MemLp (C.encode s) p μ

def classOf (hs : C.Mem p μ s) : Lp Z p μ := hs.2.toLp (C.encode s)

theorem classOf_ae (hs : C.Mem p μ s) : ⇑(C.classOf hs) =ᵐ[μ] C.encode s :=
  hs.2.coeFn_toLp

theorem classOf_eq_iff (hs : C.Mem p μ s) (ht : C.Mem p μ t) :
    C.classOf hs = C.classOf ht ↔ ∀ᵐ x ∂μ, s x = t x :=
  (hs.2.toLp_eq_toLp_iff ht.2).trans C.ae_iff

theorem classOf_add (hs : C.Mem p μ s) (ht : C.Mem p μ t) (ha : C.Mem p μ (s+t)) :
    C.classOf ha = C.classOf hs + C.classOf ht := by
  rw [classOf,classOf,classOf,← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq (map_add _ _ _))

theorem classOf_smul (a : ℂ) (hs : C.Mem p μ s) (ha : C.Mem p μ (a • s)) :
    C.classOf ha = a • C.classOf hs := by
  rw [classOf,classOf,← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_eq (map_smul _ _ _))

theorem classOf_norm [Fact (1 ≤ p)] (hs : C.Mem p μ s) :
    ‖C.classOf hs‖ = (eLpNorm (fun x => ‖C.encode s x‖) p μ).toReal := by
  rw [eLpNorm_norm,classOf,Lp.norm_toLp]

/-- Decode any fixed representative of a coordinate class. -/
def representative (u : Lp Z p μ) : ∀ x, V x := C.encode.symm u

omit [MeasurableSpace Z] in
theorem encode_representative (u : Lp Z p μ) : C.encode (C.representative u) = ⇑u :=
  C.encode.apply_symm_apply _

variable [BorelSpace Z]

theorem mem_representative (u : Lp Z p μ) : C.Mem p μ (C.representative u) := by
  rw [Mem,C.encode_representative]
  exact ⟨(Lp.stronglyMeasurable u).measurable,Lp.memLp u⟩

theorem classOf_representative (u : Lp Z p μ) : C.classOf (C.mem_representative u) = u :=
  Lp.ext ((C.classOf_ae _).trans (.of_eq (C.encode_representative u)))

theorem exists_classOf (u : Lp Z p μ) : ∃ s, ∃ hs : C.Mem p μ s, C.classOf hs = u :=
  ⟨_,_,C.classOf_representative u⟩

omit [BorelSpace Z] in
theorem pairing (hs : C.Mem 2 μ s) (ht : C.Mem 2 μ t) :
    Integrable (fun x => inner ℂ (C.encode t x) (C.encode s x)) μ ∧
    inner ℂ (C.classOf ht) (C.classOf hs) =
      ∫ x, inner ℂ (C.encode t x) (C.encode s x) ∂μ := by
  have he : (fun x => inner ℂ (C.classOf ht x) (C.classOf hs x)) =ᵐ[μ]
      fun x => inner ℂ (C.encode t x) (C.encode s x) := by
    filter_upwards [C.classOf_ae hs,C.classOf_ae ht] with x hx hy using by rw [hx,hy]
  exact ⟨(L2.integrable_inner _ _).congr he,(L2.inner_def _ _).trans (integral_congr_ae he)⟩

theorem mem_iff [SecondCountableTopology Z] :
    C.Mem p μ s ↔ Measurable (C.encode s) ∧ MemLp (fun x => ‖C.encode s x‖) p μ := by
  refine ⟨fun h => ⟨h.1,h.2.norm⟩,fun h => ⟨h.1,h.1.aestronglyMeasurable,?_⟩⟩
  rw [← eLpNorm_norm]
  exact h.2.2

end Coordinates
end Curvature.Heat.Plane
