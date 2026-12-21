import Curvature.Geometry.MetricDefinitions.Core
import Mathlib.LinearAlgebra.Projection

/-!
# Screen projection and duality

The pointwise algebra of Definition 10.57 (st:geometry:optical-def).
The frame data can also be evaluated away from the open optical domain.
All geometric conclusions require validity at the point in question.
-/

open Module Set
noncomputable section

namespace Curvature.Optical

/-- Two distinguished vectors in a space with a nondegenerate form. -/
structure Screen (V : Type*) [AddCommGroup V] [Module ℝ V] where
  flat : V ≃ₗ[ℝ] Dual ℝ V
  T : V
  N : V

namespace Screen

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Screen V)

def plane : Submodule ℝ V := LinearMap.ker (s.flat s.T) ⊓ LinearMap.ker (s.flat s.N)

theorem mem {v : V} : v ∈ s.plane ↔ s.flat s.T v = 0 ∧ s.flat s.N v = 0 := Iff.rfl

def proj : V →ₗ[ℝ] V :=
  LinearMap.id + (s.flat s.T).smulRight s.T - (s.flat s.N).smulRight s.N

def gamma : LinearMap.BilinForm ℝ s.plane :=
  s.flat.toLinearMap.compl₁₂ s.plane.subtype s.plane.subtype

theorem gamma_apply (x y : s.plane) : s.gamma x y = s.flat x y := rfl

/-- Lorentzian orthonormality, with the positive metric on the screen. -/
structure Valid : Prop where
  symm : ∀ x y, s.flat x y = s.flat y x
  time : s.flat s.T s.T = -1
  unit : s.flat s.N s.N = 1
  orthogonal : s.flat s.T s.N = 0
  positive : ∀ x : s.plane, x ≠ 0 → 0 < s.gamma x x

theorem proj_apply (v : V) :
    s.proj v = v + s.flat s.T v • s.T - s.flat s.N v • s.N := rfl

theorem proj_eq {v : V} (hv : v ∈ s.plane) : s.proj v = v := by
  rw [proj_apply, (s.mem.mp hv).1, (s.mem.mp hv).2, zero_smul, zero_smul, add_zero, sub_zero]

theorem proj_pair (v : V) (x : s.plane) : s.flat (s.proj v) x = s.flat v x := by
  obtain ⟨ht, hn⟩ := s.mem.mp x.property
  simp only [proj_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, ht, hn, smul_zero, add_zero, sub_zero]

theorem normal_part (v : V) :
    v - s.proj v ∈ Submodule.span ℝ ({s.T,s.N} : Set V) := by
  refine Submodule.mem_span_pair.mpr ⟨-s.flat s.T v, s.flat s.N v, ?_⟩
  rw [proj_apply, neg_smul]
  abel

variable {s}

namespace Valid

variable (h : s.Valid)
include h

theorem proj_formula (v : V) :
    s.proj v = v + s.flat v s.T • s.T - s.flat v s.N • s.N := by
  rw [proj_apply, h.symm s.T, h.symm s.N]

theorem orthogonal' : s.flat s.N s.T = 0 := (h.symm _ _).trans h.orthogonal

theorem proj_mem (v : V) : s.proj v ∈ s.plane := by
  rw [s.mem, s.proj_apply]
  simp only [map_sub, map_add, map_smul, smul_eq_mul, h.time, h.unit,
    h.orthogonal, h.orthogonal']
  constructor <;> ring

theorem proj_proj (v : V) : s.proj (s.proj v) = s.proj v := s.proj_eq (h.proj_mem v)

theorem proj_T : s.proj s.T = 0 := by
  simp [s.proj_apply, h.time, h.orthogonal']

theorem proj_N : s.proj s.N = 0 := by
  simp [s.proj_apply, h.unit, h.orthogonal]

theorem range : LinearMap.range s.proj = s.plane := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact h.proj_mem v
  · exact fun v hv => ⟨v, s.proj_eq hv⟩

theorem ker : LinearMap.ker s.proj = Submodule.span ℝ ({s.T,s.N} : Set V) := by
  apply le_antisymm
  · intro v hv
    have H := s.normal_part v
    rwa [LinearMap.mem_ker.mp hv, sub_zero] at H
  · intro v hv
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [LinearMap.mem_ker, h.proj_T, h.proj_N]

/-- The same projection with its natural target. -/
def project : V →ₗ[ℝ] s.plane := s.proj.codRestrict s.plane h.proj_mem

theorem project_coe (v : V) : (h.project v : V) = s.proj v := rfl

theorem project_subtype (x : s.plane) : h.project x = x :=
  Subtype.ext (s.proj_eq x.property)

theorem complementary : IsCompl s.plane (Submodule.span ℝ ({s.T,s.N} : Set V)) := by
  rw [← h.ker]
  have he : LinearMap.ker s.proj = LinearMap.ker h.project := by
    ext x
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val (LinearMap.mem_ker.mp hx)⟩
  rw [he]
  exact LinearMap.isCompl_of_proj h.project_subtype

variable [FiniteDimensional ℝ V]

theorem finrank_plane : finrank ℝ s.plane = finrank ℝ V - 2 := by
  let L := (s.flat s.T).prod (s.flat s.N)
  have he : LinearMap.range L = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨a,b⟩
    refine ⟨(-a) • s.T + b • s.N, ?_⟩
    change (s.flat s.T _, s.flat s.N _) = (a,b)
    simp [h.time, h.unit, h.orthogonal, h.orthogonal']
  have hr := L.finrank_range_add_finrank_ker
  rw [he, finrank_top, finrank_prod, finrank_self, show LinearMap.ker L = s.plane from
    LinearMap.ker_prod _ _] at hr
  omega

theorem ortho : ∃ b : Basis (Fin (finrank ℝ V - 2)) ℝ s.plane, Observer.OrthoFrame s.gamma b :=
  exists_ortho_frame (B := s.gamma) (fun u v => h.symm u v) h.positive h.finrank_plane

omit [FiniteDimensional ℝ V] in
theorem nondegenerate : s.gamma.Nondegenerate := by
  have H (u : s.plane) (hu : ∀ v, s.gamma u v = 0) : u = 0 := by
    by_contra hn
    exact (h.positive _ hn).ne' (hu u)
  exact ⟨H, fun u hu => H u fun v => (h.symm u v).trans (hu v)⟩

def screenFlat : s.plane ≃ₗ[ℝ] Dual ℝ s.plane := s.gamma.toDual h.nondegenerate

theorem screenFlat_apply (u v : s.plane) : h.screenFlat u v = s.gamma u v := rfl

/-- Raising a restricted one-form is projecting its ambient dual. -/
theorem sharp (a : Dual ℝ V) :
    h.screenFlat.symm (a.comp s.plane.subtype) = h.project (s.flat.symm a) := by
  apply h.screenFlat.injective
  rw [LinearEquiv.apply_symm_apply]
  ext x
  rw [h.screenFlat_apply, s.gamma_apply, h.project_coe, s.proj_pair,
    LinearEquiv.apply_symm_apply]
  rfl

omit h [FiniteDimensional ℝ V] in
theorem sharp_pair (a : Dual ℝ V) (x : s.plane) :
    s.flat (s.proj (s.flat.symm a)) x = a x := by
  rw [s.proj_pair, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- In particular, the projected cometric is the inverse metric plus
the time square minus the spatial normal square. -/
theorem cometric (a b : Dual ℝ V) :
    a (s.proj (s.flat.symm b)) =
      a (s.flat.symm b) + a s.T * b s.T - a s.N * b s.N := by
  rw [h.proj_formula, LinearEquiv.apply_symm_apply, map_sub, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]
  ring

end Valid
end Screen
end Curvature.Optical
