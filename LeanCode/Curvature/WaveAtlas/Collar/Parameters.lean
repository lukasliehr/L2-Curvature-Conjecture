import Curvature.Measure.Coarea.NullSetting.Product
import Curvature.Geometry.Temporal.Basic
import Curvature.Introduction.Maximal
import Curvature.Harmonic.SmallCarrier.Model
import Curvature.WaveAtlas.Atlas.Layout
import Curvature.Einstein.Spacetime

/-!
# Parameters, product labels and actual fibres of a mixed wave collar

Definition `st:graph-a:setting`. Keep the original label topology
and smooth atlas on each clock level. The parameter interval is open,
so the product has its ordinary smooth structure.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open NormalFoliation (Data)
open Einstein (point spacetime)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "Q₄" => 𝓘(ℝ,Einstein.X)


structure CollarParameters where
  r : ℝ
  R : ℝ
  N : ℕ
  Nstar : ℕ
  Λ : ℝ
  M : ℝ
  a : ℝ
  R' : ℝ
  r_mem : r ∈ Ioc (0:ℝ) 1
  R_ge : 1 ≤ R
  lambda_ge : 1 ≤ Λ
  M_ge : 1 ≤ M
  a_mem : a ∈ Ioc (0:ℝ) 1
  end_ge : R+2 ≤ R'

namespace CollarParameters

variable (p : CollarParameters)

abbrev interval : TopologicalSpace.Opens ℝ := ⟨Ioo (-p.a) p.a,isOpen_Ioo⟩

def domain : Time.Domain where
  carrier := p.interval
  connected := ordConnected_Ioo
  proper := by
    have := p.a_mem.1
    exact ⟨0,⟨by linarith,this⟩,p.a/2,⟨by linarith,by linarith⟩,by linarith⟩

def origin : p.interval := ⟨0,neg_lt_zero.mpr p.a_mem.1,p.a_mem.1⟩

open Classical in
/-- The extension is used only to present coordinate maps on model spaces. -/
def restrictTime (t : ℝ) : p.interval :=
  if ht : t ∈ p.interval then ⟨t,ht⟩ else p.origin

@[simp] theorem restrictTime_val (t : p.interval) : p.restrictTime t.val = t := by
  rw [restrictTime,dif_pos t.property]

theorem end_pos : 0 < p.R' := by linarith [p.R_ge,p.end_ge]

abbrev Local := Index p.r p.R p.N
abbrev Product (D : MaximalData) := p.interval × D.M

end CollarParameters

namespace CollarProduct

variable {p : CollarParameters} {D : MaximalData}

def projection (q : p.Product D) : p.domain := q.1
abbrev clock (q : p.Product D) := Coarea.ZeroShift.clock q

theorem clock_factor : (clock (p := p) (D := D)) = p.domain.coord ∘ projection := rfl

theorem clock_range : range (clock (p := p) (D := D)) = Ioo (-p.a) p.a := by
  obtain ⟨x⟩ := D.nonempty
  exact Set.ext fun s => ⟨fun ⟨q,hq⟩ => hq ▸ q.1.property,fun hs => ⟨(⟨s,hs⟩,x),rfl⟩⟩

theorem clock_smooth : SmoothScalar A (clock (p := p) (D := D)) :=
  Coarea.ZeroShift.smooth_clock

theorem clock_deriv (q : p.Product D) (v : TangentSpace A q) :
    mvfderiv A clock q v = (v : ℝ × X).1 :=
  Coarea.ZeroShift.clock_deriv q v

abbrev Fibre (D : MaximalData) (s : p.domain) := Temporal.Leaf p.domain (clock (p := p) (D := D)) s

def fibreLabels (s : p.domain) : Fibre D s ≃ₜ D.M where
  toFun z := z.val.2
  invFun x := ⟨(s,x),rfl⟩
  left_inv z := Subtype.ext (Prod.ext (Subtype.ext z.property.symm) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

@[implicit_reducible] def fibreCharts (p : CollarParameters) (D : MaximalData) :
    ∀ s : p.domain, ChartedSpace X (Fibre D s) :=
  fun s => Harmonic.SmallCarrier.inducedCharts (fibreLabels s)

theorem fibreManifold : letI := fibreCharts p D
    ∀ s : p.domain, IsManifold S ∞ (Fibre D s) :=
  fun s => Harmonic.SmallCarrier.inducedManifold (fibreLabels s)

def identify (D : MaximalData) (s : p.domain) : letI := fibreCharts p D
    Diffeomorph S S D.M (Fibre D s) ∞ :=
  letI := fibreCharts p D
  (Harmonic.SmallCarrier.inducedDiffeomorph (fibreLabels (D := D) s)).symm

theorem inclusion_identify (s : p.domain) (x : D.M) :
    (identify D s x).val = (s,x) := rfl

theorem inclusion_deriv (s : p.interval) (x : D.M) (v : TangentSpace S x) :
    mfderiv S A (fun y : D.M => (s,y)) x v = (0,v) :=
  NormalFoliation.leaf_deriv s x v

theorem inclusion_image (s : p.interval) (x : D.M) :
    LinearMap.range (mfderiv S A (fun y : D.M => (s,y)) x).toLinearMap =
      LinearMap.ker (mvfderiv A clock (s,x)).toLinearMap := by
  ext v
  change (∃ w, mfderiv S A (fun y : D.M => (s,y)) x w = v) ↔ mvfderiv A clock (s,x) v = 0
  rw [clock_deriv]
  constructor
  · rintro ⟨w,rfl⟩
    rw [inclusion_deriv]
  · intro hv
    exact ⟨(v : ℝ × X).2,(inclusion_deriv s x _).trans (Prod.ext hv.symm rfl)⟩

end CollarProduct
end Curvature.WaveAtlas
