import Curvature.Heat.Plane.Bundle

/-!
# The complex covariant derivative in the global chart

Definition 22.10(2)–(3) (`st:heat-a:plane`). All formulas on an open set
are for actual sections, with restriction justified by equality of germs.
Only real tangent directions are used. The output slot records the
coordinate components in the canonical basis.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped Bundle ContDiff Manifold Topology
noncomputable section

namespace Curvature.Heat.Plane.BundleData
open Sobolev Complexified

local notation "I" => 𝓘(ℝ, X)

variable (B : BundleData) {U : Set X} {x : X}

abbrev RegularAt (s : B.RealSection) (x : X) :=
  MDifferentiableAt I ((I).prod 𝓘(ℝ,B.A)) (fun x => TotalSpace.mk' B.A x (s x)) x

theorem regularAt {s : B.Section} (h : B.SmoothOn s U) (ho : IsOpen U) (hx : x ∈ U) :
    B.RegularAt (B.re s) x ∧ B.RegularAt (B.im s) x :=
  ⟨(h.1.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp),
    (h.2.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)⟩

/-- Apply the given connection to the two intrinsic real sections. -/
def along (s : B.Section) (x v : X) : B.Fibre x :=
  ofPair (B.D (B.re s) x v) (B.D (B.im s) x v)

/-- The two components of a section of the tensor product of the
cotangent bundle and the complex bundle. -/
def cov (s : B.Section) : B.Form := fun x i => B.along s x (axis i)

theorem along_components (s : B.Section) (x v : X) :
    B.along s x v = ∑ i, (v i : ℂ) • B.cov s x i := by
  let L : X →ₗ[ℝ] B.Fibre x :=
    { toFun := B.along s x
      map_add' u w := by
        rw [along,along,along,Fibre.add_pair]
        exact congrArg₂ ofPair (map_add (B.D (B.re s) x) u w)
          (map_add (B.D (B.im s) x) u w)
      map_smul' a u := by
        rw [RingHom.id_apply,← Complex.coe_smul,along,along,Fibre.smul_pair]
        simp only [Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero,add_zero]
        exact congrArg₂ ofPair (map_smul (B.D (B.re s) x) a u)
          (map_smul (B.D (B.im s) x) a u) }
  have h := congrArg L (sum_coord_axis v).symm
  rw [map_sum] at h
  simp only [map_smul,← Complex.coe_smul] at h
  exact h

variable {s t : B.Section}

@[simp] theorem along_zero (x v : X) : B.along 0 x v = 0 := by
  simp [along,B.D.zero]

theorem along_congr (ho : IsOpen U) (hx : x ∈ U)
    (hs : B.SmoothOn s U) (ht : B.SmoothOn t U)
    (he : ∀ᶠ y in 𝓝 x, s y = t y) (v : X) :
    B.along s x v = B.along t x v := by
  obtain ⟨hr,hi⟩ := B.regularAt hs ho hx
  obtain ⟨hr',hi'⟩ := B.regularAt ht ho hx
  have er : ∀ᶠ y in 𝓝 x, B.re s y = B.re t y := he.mono fun y h => congrArg (realPart _) h
  have ei : ∀ᶠ y in 𝓝 x, B.im s y = B.im t y := he.mono fun y h => congrArg Fibre.imag h
  rw [along,along,B.D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hr hr' univ_mem er,
    B.D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hi hi' univ_mem ei]

theorem along_add (ho : IsOpen U) (hx : x ∈ U)
    (hs : B.SmoothOn s U) (ht : B.SmoothOn t U) (v : X) :
    B.along (s+t) x v = B.along s x v + B.along t x v := by
  obtain ⟨hr,hi⟩ := B.regularAt hs ho hx
  obtain ⟨hr',hi'⟩ := B.regularAt ht ho hx
  rw [along,along,along,B.re_add,B.im_add,B.D.isCovariantDerivativeOnUniv.add hr hr',
    B.D.isCovariantDerivativeOnUniv.add hi hi',Fibre.add_pair]
  rfl

theorem along_smul (ho : IsOpen U) (hx : x ∈ U)
    (hs : B.SmoothOn s U) (a : ℂ) (v : X) :
    B.along (a • s) x v = a • B.along s x v := by
  obtain ⟨hr,hi⟩ := B.regularAt hs ho hx
  have sub (u w : B.RealSection) (hu : B.RegularAt u x) (hw : B.RegularAt w x) :
      B.D (u-w) x v = B.D u x v - B.D w x v := Current.along_sub B.D hu hw (fun _ => v)
  rw [along,along,B.re_smul,B.im_smul,Fibre.smul_pair,
    sub _ _ hr.smul_const_section hi.smul_const_section,
    B.D.isCovariantDerivativeOnUniv.add hi.smul_const_section hr.smul_const_section,
    B.D.isCovariantDerivativeOnUniv.smul_const _ hr,
    B.D.isCovariantDerivativeOnUniv.smul_const _ hi,
    B.D.isCovariantDerivativeOnUniv.smul_const _ hi,
    B.D.isCovariantDerivativeOnUniv.smul_const _ hr]
  rfl

theorem smooth_along (ho : IsOpen U) (hs : B.SmoothOn s U)
    (Y : X → X) (hY : ContDiffOn ℝ ∞ Y U) :
    B.SmoothOn (fun x => B.along s x (Y x)) U := by
  have hy := (contMDiffOn_vectorSpace_iff_contDiffOn (𝕜 := ℝ)
    (V := fun x => (Y x : TangentSpace I x))).mpr hY
  change B.SmoothOn (B.complex (fun x => B.D (B.re s) x (Y x))
    (fun x => B.D (B.im s) x (Y x))) U
  rw [SmoothOn,B.re_complex,B.im_complex]
  exact ⟨Current.smooth_along B.D (B.regular _ ho) hs.1 hy,
    Current.smooth_along B.D (B.regular _ ho) hs.2 hy⟩

theorem smooth_cov (ho : IsOpen U) (hs : B.SmoothOn s U) (i : Fin 2) :
    B.SmoothOn (fun x => B.cov s x i) U :=
  B.smooth_along ho hs (fun _ => axis i) contDiffOn_const

theorem cov_supported (hs : B.SmoothOn s univ) (hk : Supported s) :
    Supported (B.cov s) := by
  obtain ⟨K,hK,h⟩ := hk
  refine ⟨K,hK,fun x hx => ?_⟩
  have he : ∀ᶠ y in 𝓝 x, s y = (0 : B.Section) y :=
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) h
  funext i
  exact (B.along_congr isOpen_univ (mem_univ x) hs (B.smoothOn_zero _) he (axis i)).trans
    (B.along_zero _ _)

/-- Finite coordinate tuples of tests. Their support is contained in the
finite union of the component supports. -/
def formTests : Submodule ℂ B.Form where
  carrier := {z | ∀ i, (fun x => z x i) ∈ B.tests}
  zero_mem' := fun _ => B.tests.zero_mem
  add_mem' hu hv := fun i => B.tests.add_mem (hu i) (hv i)
  smul_mem' a _ hu := fun i => B.tests.smul_mem a (hu i)

def testDeriv : B.tests →ₗ[ℂ] B.formTests where
  toFun s := ⟨B.cov s.val,fun i => ⟨B.smooth_cov isOpen_univ s.property.1 i,by
    obtain ⟨K,hK,h⟩ := B.cov_supported s.property.1 s.property.2
    exact ⟨K,hK,fun x hx => congrFun (h x hx) i⟩⟩⟩
  map_add' s t := Subtype.ext (funext fun x => funext fun i =>
    B.along_add isOpen_univ (mem_univ x) s.property.1 t.property.1 (axis i))
  map_smul' a s := Subtype.ext (funext fun x => funext fun i =>
    B.along_smul isOpen_univ (mem_univ x) s.property.1 a (axis i))

end Curvature.Heat.Plane.BundleData
