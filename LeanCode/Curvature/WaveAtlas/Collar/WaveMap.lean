import Curvature.WaveAtlas.Collar.Product
import Curvature.Einstein.Reduced.Metric
import Curvature.Einstein.CanonicalRegions.Basic
import Curvature.WaveAtlas.Atlas.Bounds

/-!
# Wave charts on product patches

Definition `st:graph-a:setting`. The time axis of the coordinate
metric fixes the wave coordinates. The initial velocity instead
differentiates the spatial map along the product label path.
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


open Sobolev (axis)

variable {p : CollarParameters} {D : MaximalData}

structure WaveMap (d : Data (E := X) p.interval D.M)
    (ψ : OpenPartialHomeomorph D.M X) (U : Set D.M) where
  e : OpenPartialHomeomorph (p.Product D) (ℝ × X)
  source : e.source = univ ×ˢ U
  atlas : e ∈ maximalAtlas A ∞ (p.Product D)
  time : ∀ q ∈ e.source, (e q).1 = q.1.val
  harmonic : ∀ i : Fin 3, ∀ q ∈ e.source, d.smooth.wave (fun z => (e z).2 i) q = 0
  initial : ∀ x ∈ U, (e (p.origin,x)).2 = ψ x
  velocity : ∀ x ∈ U, mfderiv A S (fun z => (e z).2) (p.origin,x)
    (NormalFoliation.Data.timeField X (p.origin,x)) = 0

namespace WaveMap

variable {d : Data (E := X) p.interval D.M} {ψ : OpenPartialHomeomorph D.M X}
    {U : Set D.M} (χ : WaveMap d ψ U)

def y (q : p.Product D) := (χ.e q).2

def Y (z : ℝ × X) := χ.y (p.restrictTime z.1,ψ.symm z.2)
def Z (z : ℝ × X) := point z.1 (χ.Y z)

theorem mem_source (q : p.Product D) : q ∈ χ.e.source ↔ q.2 ∈ U := by
  rw [χ.source]
  exact and_iff_right (mem_univ _)

theorem chart_apply (s : p.interval) {x : D.M} (hx : x ∈ U) :
    χ.e (s,x) = (s.val,χ.y (s,x)) :=
  Prod.ext (χ.time _ ((χ.mem_source _).mpr hx)) rfl

theorem label_apply (s : p.interval) (ξ : X) :
    χ.Y (s.val,ξ) = χ.y (s,ψ.symm ξ) := by
  simp only [Y,p.restrictTime_val]

theorem Z_apply (s : p.interval) {ξ : X} (hξ : ψ.symm ξ ∈ U) :
    χ.Z (s.val,ξ) = spacetime (χ.e (s,ψ.symm ξ)) := by
  rw [χ.chart_apply s hξ,Z,χ.label_apply]
  rfl

def target : Set Einstein.X := spacetime.symm ⁻¹' χ.e.target

theorem target_open : IsOpen χ.target := χ.e.open_target.preimage spacetime.symm.continuous

theorem mem_target (t : ℝ) (x : X) : point t x ∈ χ.target ↔ (t,x) ∈ χ.e.target := by
  simp [target]

theorem Z_mem (s : p.interval) {ξ : X} (hξ : ψ.symm ξ ∈ U) : χ.Z (s.val,ξ) ∈ χ.target := by
  rw [χ.Z_apply s hξ,target,mem_preimage,spacetime.symm_apply_apply]
  exact χ.e.map_source ((χ.mem_source _).mpr hξ)

/-- Pull back the product metric by the inverse of the actual wave chart. -/
def entry (w : Einstein.X) (i j : Fin 4) :=
  Curvature.Atlas.coefficients χ.e d.metric (spacetime.symm w)
    (spacetime.symm (axis i)) (spacetime.symm (axis j))

def G (w : Einstein.X) : Einstein.Sym 4 :=
  Einstein.symmetric (Matrix.of (χ.entry w))
    (Matrix.IsSymm.ext (fun _ _ => d.metric_symm _ _ _))

theorem G_apply (w : Einstein.X) (i j : Fin 4) :
    (χ.G w).val i j = χ.entry w i j := rfl

theorem G_smooth : ContDiffOn ℝ ∞ χ.G χ.target := by
  apply Einstein.symmetric_smooth
  intro i j
  have he : ContDiffOn ℝ ∞ (Curvature.Atlas.coefficients χ.e d.metric ∘ spacetime.symm) χ.target :=
    (d.smooth.chart_metric χ.atlas).smooth.comp spacetime.symm.contDiff.contDiffOn
      (fun _ hw => hw)
  exact (he.clm_apply contDiffOn_const).clm_apply contDiffOn_const

def inverse (w : Einstein.X) := (χ.G w).val⁻¹
def Γ (w : Einstein.X) := Einstein.christoffel (χ.G w) (Einstein.jet χ.G w)

/-- The spatial Sobolev norm uses all sixteen matrix entries. -/
def deviation (t : ℝ) (x : X) := Einstein.entryMap 4 (χ.G (point t x) - Einstein.eta)

def endSize (t : ℝ) :=
  Weighted.weightedNorm (exterior (2*p.R')) 2 (-1/2) (χ.deviation t)

theorem deviation_smooth (t : ℝ) {V : Set X} (ht : MapsTo (point t) V χ.target) :
    ContDiffOn ℝ ∞ (χ.deviation t) V := by
  have he : ContDiff ℝ ∞ (point t) :=
    spacetime.contDiff.comp (contDiff_const.prodMk contDiff_id)
  exact (Einstein.entryMap 4).contDiff.comp_contDiffOn
    ((χ.G_smooth.comp he.contDiffOn ht).sub contDiffOn_const)

end WaveMap
end Curvature.WaveAtlas
