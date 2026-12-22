import Curvature.FIO.Spectral

/-!
# Annular pairs on the spectral graph

Lemma 26.6 (`fio:weights`). Both entries of the annular core are
L² classes. The chosen scalar bands always fit in a common band.
The embedded pair has the square-sum norm, and its graph coordinate
is the pair obtained by applying the annular radius on each entry.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO.Weights
open Initial.Inversion (Band Dstar band supported S₀)

abbrev Core := Dstar × Dstar

def pair (u v : Scalar) : H := WithLp.toLp 2 ![u,v]

@[simp] theorem pair_zero (u v : Scalar) : pair u v 0 = u := rfl
@[simp] theorem pair_one (u v : Scalar) : pair u v 1 = v := rfl

theorem pair_surj (u : H) : pair (u 0) (u 1) = u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem pair_sq (u v : Scalar) : ‖pair u v‖^2 = ‖u‖^2 + ‖v‖^2 := pair_norm _

def base : Core →ₗ[ℂ] H where
  toFun h := pair h.1.val h.2.val
  map_add' f g := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c h := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

@[simp] theorem base_zero (h : Core) : base h 0 = h.1.val := rfl
@[simp] theorem base_one (h : Core) : base h 1 = h.2.val := rfl

theorem base_injective : Function.Injective base := by
  intro f g h
  exact Prod.ext (Subtype.ext (congrArg (fun z : H => z 0) h))
    (Subtype.ext (congrArg (fun z : H => z 1) h))

theorem mem_base (u : H) :
    u ∈ Set.range base ↔ ∃ B : Band, ∀ i, B.On (u i) := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨(band h.1).join (band h.2),fun i => ?_⟩
    fin_cases i
    · exact (supported h.1).mono fun _ he ho => he fun hm => ho ((band h.1).left _ hm)
    · exact (supported h.2).mono fun _ he ho => he fun hm => ho ((band h.1).right _ hm)
  · rintro ⟨B,hB⟩
    exact ⟨(⟨u 0,B,hB 0⟩,⟨u 1,B,hB 1⟩),pair_surj u⟩

def scale : Core ≃ₗ[ℂ] Core :=
  Initial.Inversion.radius.prodCongr Initial.Inversion.radius

@[simp] theorem scale_fst (h : Core) : (scale h).1 = Initial.Inversion.radius h.1 := rfl
@[simp] theorem scale_snd (h : Core) : (scale h).2 = Initial.Inversion.radius h.2 := rfl

theorem scale_radius (h : Core) : Radius (base h) (base (scale h)) := by
  intro i
  fin_cases i
  · exact Initial.Inversion.radius_ae h.1
  · exact Initial.Inversion.radius_ae h.2

section Lift

variable {B : Type*} [AddCommGroup B] [Module ℂ B]

/-- A graph lift only needs a linear value map. Uniqueness forces
linearity of the second coordinate. -/
def ofRadius (f : B →ₗ[ℂ] H) (r : B → H) (hr : ∀ x, Radius (f x) (r x)) :
    B →ₗ[ℂ] X₁ where
  toFun x := ⟨WithLp.toLp 2 (f x,r x),hr x⟩
  map_add' x y := by
    apply value_injective
    rw [map_add value]
    exact map_add f x y
  map_smul' c x := by
    apply value_injective
    rw [map_smul value]
    exact map_smul f c x

theorem ofRadius_value (f : B →ₗ[ℂ] H) (r : B → H) (hr : ∀ x, Radius (f x) (r x)) (x : B) :
    value (ofRadius f r hr x) = f x := rfl

theorem ofRadius_radius (f : B →ₗ[ℂ] H) (r : B → H) (hr : ∀ x, Radius (f x) (r x)) (x : B) :
    radius (ofRadius f r hr x) = r x := rfl

def lift (f : B →ₗ[ℂ] H) (h : ∀ x, f x ∈ Set.range value) : B →ₗ[ℂ] X₁ :=
  ofRadius f (fun x => radius (h x).choose) fun x =>
    Eq.mp (congrArg (fun y => Radius y (radius (h x).choose)) (h x).choose_spec)
      (radius_ae (h x).choose)

theorem lift_value (f : B →ₗ[ℂ] H) (h : ∀ x, f x ∈ Set.range value) (x : B) :
    value (lift f h x) = f x := rfl

theorem lift_radius (f : B →ₗ[ℂ] H) (h : ∀ x, f x ∈ Set.range value) (x : B) {r : H}
    (hr : Radius (f x) r) : radius (lift f h x) = r := (radius_ae _).unique hr

end Lift

def graph : Core →ₗ[ℂ] X₁ := ofRadius base (base ∘ scale) scale_radius

theorem graph_value (h : Core) : value (graph h) = base h := rfl

theorem graph_radius (h : Core) : radius (graph h) = base (scale h) := rfl

def test (u : Spectral.Core) : Core := (S₀.value (u 0),S₀.value (u 1))

theorem test_base (u : Spectral.Core) : base (test u) = Spectral.ordinary u :=
  pair_surj (Spectral.ordinary u)

theorem test_graph (u : Spectral.Core) : graph (test u) = Spectral.includeCore u :=
  value_injective (test_base u)

theorem base_dense : DenseRange base := by
  intro u
  refine closure_mono ?_ (Spectral.ordinary_dense u)
  rintro _ ⟨v,rfl⟩
  exact ⟨test v,test_base v⟩

theorem graph_dense : DenseRange graph := by
  intro u
  refine closure_mono ?_ (Spectral.intersection_dense u)
  rintro _ ⟨v,rfl⟩
  exact ⟨test v,test_graph v⟩

def weightedCore : Core →ₗ[ℂ] H := Spectral.joint.toLinearMap.comp graph

theorem weightedCore_eq (h : Core) : weightedCore h = base h + base (scale h) := rfl

theorem weightedCore_dense : DenseRange weightedCore := by
  intro u
  refine closure_mono ?_ (Spectral.ordinary_dense u)
  rintro _ ⟨v,rfl⟩
  refine ⟨test (fun i => Spectral.unweight (v i)),?_⟩
  change Spectral.joint (graph _) = _
  rw [test_graph,Spectral.joint_test]

end Curvature.FIO.Weights
