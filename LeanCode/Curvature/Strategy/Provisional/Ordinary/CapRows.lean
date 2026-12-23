import Curvature.Strategy.Provisional.CapEnergy
import Curvature.Strategy.Provisional.CapMetric
import Curvature.Strategy.Provisional.Ordinary.FaceNorms

/-!
# The cap rows of a full face in fixed-face charts

For `st:fd152-2:ordinary`. The seven norms of the ordinary cap row are intrinsic norms on the
initial section. In the graph chart they are the terms of the cap energy, and in every chart they
are the cap terms of the fixed-face data. The first metric derivative at time zero is bounded in
the angular and in the graph coordinates by the cap bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Heat.Plane (Comparable)
open Optical
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.Cylinder (domain)
open Optical.FixedFace (form_bilinear form_covector form_ext form_scalar zeroth)
open Optical.InitialCap (areaNorm)
open Optical.Lapse (slab)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)
open Sobolev (axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The seven norms on the initial section of `st:fd109-2:ordinary-data`, those of `χ` and `ζ` in
`L²` and `L⁴` and those of `d_Pτ`, `μ` and `Bb` in `L²`. -/
def capRows {S : ℝ} (T : TransportedDatum S) (σ : Sign) (θ : Sphere) (c : ℝ) : ℝ≥0∞ :=
  capNorm T σ θ c 2 (chiField T σ θ) + capNorm T σ θ c 4 (chiField T σ θ) +
    capNorm T σ θ c 2 (zetaField T σ θ) + capNorm T σ θ c 4 (zetaField T σ θ) +
      capNorm T σ θ c 2 (dTauField T σ θ) + capNorm T σ θ c 2 (massField T σ θ) +
        capNorm T σ θ c 2 (incomingField T σ θ)

/-- The spatial derivative of a slab function on a slice. -/
theorem slice_fderiv {S : ℝ} {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S)) {t : ℝ}
    (ht : t ∈ Icc 0 S) (x Y : Space) : fderiv ℝ (fun x => f (t,x)) x Y =
      fderivWithin ℝ f (slab S) (t,x) (0,Y) := by
  have hd := (hf.differentiableOn (by simp) (t,x) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
  have hm : MapsTo (fun x : Space => (t,x)) univ (slab S) := fun y _ => ⟨ht,mem_univ _⟩
  have h := hd.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt hm
  rw [hasFDerivWithinAt_univ] at h
  exact congrArg (fun L : Space →L[ℝ] ℝ => L Y) h.fderiv

variable {S Λ d : ℝ} {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

namespace Inputs.FaceLink

variable {I : Inputs P D hs S d z} {hc : Compared I.toFramed Λ} {a K : ℝ}
    {ha : a ∈ Icc (0:ℝ) 1} {hm : (1 + 2 * √2) * z.m ≤ a} {σ : Sign} {θ : Sphere}

local notation "𝓣" => I.transported

section Slices
variable {C : FaceChart I.transported σ θ} {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ}
    (H : I.FaceLink hc ha hm C F v)
include H

theorem slices_mass : F.Slices (massField 𝓣 σ θ) fun q => zeroth (F.mass q) :=
  fun _ hq _ => H.opposite.mass hq

theorem slices_incoming : F.Slices (incomingField 𝓣 σ θ) fun q => zeroth (F.incomingLapse q) :=
  fun _ hq _ => H.opposite.incoming hq

local notation "𝓗" => F.plane v I.full_interval

/-- The cap rows are the cap terms of the fixed-face data in every chart. -/
theorem cap_rows : capRows 𝓣 σ θ v = (𝓗).cap (F.shear v) 2 + (𝓗).cap (F.shear v) 4 +
    (𝓗).cap (F.torsion v) 2 + (𝓗).cap (F.torsion v) 4 +
      (𝓗).cap (F.sectionGradient v F.tau) 2 + (𝓗).cap (F.onFace v F.mass) 2 +
        (𝓗).cap (F.onFace v F.incomingLapse) 2 := by
  have h₁ := H.cap (fun _ hq => H.length_field (G := chiField 𝓣 σ θ) H.opposite.slices_chi hq)
  have h₂ := H.cap (fun _ hq => H.length_field (G := zetaField 𝓣 σ θ) H.opposite.slices_zeta hq)
  have h₃ := H.cap (fun _ hq => H.length_field (G := dTauField 𝓣 σ θ) H.opposite.slices_dTau hq) 2
  have h₄ := H.cap (fun _ hq => H.length_field H.slices_mass hq) 2
  have h₅ := H.cap (fun _ hq => H.length_field H.slices_incoming hq) 2
  rw [capRows,h₁,h₁,h₂,h₂,h₃,h₄,h₅,F.shear_eq]
  rfl

end Slices

section Graph
variable {L : I.Labels hc} {F : FixedFace.Charts (I.lapseData hc ha hm) K} {v : ℝ}
    (H : I.FaceLink hc ha hm (L.graphChart σ θ) F v)
include H

theorem graph_point (y : R₂) : F.faceIn v (0,y) = (0,(L.capSection σ θ v).X y) :=
  (H.point (0,y)).trans (Prod.ext rfl (L.capSection_X σ θ v y).symm)

/-- The tangent vectors of the section and of the chart at time zero. -/
theorem graph_tangent (y w : R₂) : fderiv ℝ (L.capSection σ θ v).X y w =
    fderiv ℝ (F.Φ 0) (v,y) (0,w) := by
  have hX : (L.capSection σ θ v).X = fun y => F.Φ 0 (v,y) :=
    funext fun y => (congrArg Prod.snd (H.graph_point y)).symm
  have hd := (((F.Φ 0).contDiff.differentiable (by simp)) (v,y)).hasFDerivAt
  have h := (hd.comp y (hasFDerivAt_prodMk_right v y)).fderiv
  rw [hX]
  exact congrArg (fun L : R₂ →L[ℝ] Space => L w) h

variable {B : Space → Chart.Form Space} {α : Space → Space →L[ℝ] ℝ} {f : Space → ℝ}

theorem graph_bilinear {G : SlotField 2} {R} (h : F.Slices G R)
    (hB : ∀ x X Y, B x X Y = G (0,x) fun i => (0,![X,Y] i)) (y : R₂) :
    (L.capSection σ θ v).bilinear B y = F.faceField v R (0,y) := form_ext fun w => by
  have hz : ((0:ℝ),y) ∈ domain S := ⟨zero_time 𝓣,mem_univ _⟩
  rw [F.form_slices v I.full_interval hz h,H.graph_point y,InitialCap.Section.bilinear,
    form_bilinear]
  refine (hB _ _ _).trans (congrArg _ (funext fun i => ?_))
  fin_cases i <;> exact Prod.ext rfl (H.graph_tangent y _)

theorem graph_covector {G : SlotField 1} {R} (h : F.Slices G R)
    (hB : ∀ x X, α x X = G (0,x) fun _ => (0,X)) (y : R₂) :
    (L.capSection σ θ v).covector α y = F.faceField v R (0,y) := form_ext fun w => by
  have hz : ((0:ℝ),y) ∈ domain S := ⟨zero_time 𝓣,mem_univ _⟩
  rw [F.form_slices v I.full_interval hz h,H.graph_point y,InitialCap.Section.covector,
    form_covector]
  refine (hB _ _).trans (congrArg _ (funext fun i => ?_))
  fin_cases i
  exact Prod.ext rfl (H.graph_tangent y _)

theorem graph_scalar {G : SlotField 0} {R} (h : F.Slices G R) (hB : ∀ x w, f x = G (0,x) w)
    (y : R₂) : (L.capSection σ θ v).scalar f y = F.faceField v R (0,y) := form_ext fun w => by
  have hz : ((0:ℝ),y) ∈ domain S := ⟨zero_time 𝓣,mem_univ _⟩
  rw [F.form_slices v I.full_interval hz h,H.graph_point y]
  exact (form_scalar (z := (0,y)) (fun q => f ((L.capSection σ θ v).X q.2)) w).trans (hB _ _)

/-- The covector `d_Pτ` of the cap arrays is the slab covector at time zero. -/
theorem graph_dTau (x X : Space) : (capArrays 𝓣 σ).dP θ x ((capArrays 𝓣 σ).tau θ) X =
    dTauField 𝓣 σ θ (0,x) fun _ => (0,X) := by
  have hp : ((0:ℝ),x) ∈ slab S := ⟨zero_time 𝓣,mem_univ x⟩
  have hf : (capArrays 𝓣 σ).tau θ = fun x => F.tau (0,x) :=
    funext fun x => H.opposite.trace ⟨zero_time 𝓣,mem_univ x⟩
  have h₁ : (capArrays 𝓣 σ).dP θ x ((capArrays 𝓣 σ).tau θ) X =
      fderivWithin ℝ F.tau (slab S) (0,x) (0,I.transported.proj σ (0,x) θ X) := by
    rw [hf]
    exact slice_fderiv F.tau_smooth (zero_time 𝓣) x _
  have h₂ := H.opposite.trace_deriv hp
  have h₃ := I.transported.phase_proj (σ := σ) (θ := θ) (p := (0,x)) (zero_time 𝓣) (0,X)
  rw [h₁,← h₂]
  exact congrArg (NormalSlab.diff (I.lapseData hc ha hm).times
    (fun q => PhaseSlab.tau (I.transported.phase σ) q θ) (0,x)) h₃.symm

/-- The cap energy of the graph section consists of the intrinsic cap rows. -/
theorem graph_energy : capEnergy (L.capSection σ θ v) (capArrays 𝓣 σ)
    ((F.plane v I.full_interval).P 0) = capRows 𝓣 σ θ v := by
  have hn {r : ℕ} {G : Bootstrap.Field r} {U : SlabField 0 r} (h : ∀ y, G y = U (0,y))
      (q : ℝ≥0∞) : areaNorm ((F.plane v I.full_interval).P 0) q G =
        (F.plane v I.full_interval).cap U q := by
    rw [areaNorm,funext h]
    rfl
  have h₁ := hn (H.graph_bilinear (B := (capArrays 𝓣 σ).chi θ) (G := chiField 𝓣 σ θ)
    H.opposite.slices_chi fun _ _ _ => rfl)
  have h₂ := hn (H.graph_covector (α := (capArrays 𝓣 σ).zeta θ) (G := zetaField 𝓣 σ θ)
    H.opposite.slices_zeta fun _ _ => rfl)
  have h₃ := hn (H.graph_covector (G := dTauField 𝓣 σ θ) H.opposite.slices_dTau H.graph_dTau) 2
  have h₄ := hn (H.graph_scalar (f := (capArrays 𝓣 σ).M θ) H.slices_mass fun _ _ => rfl) 2
  have h₅ := hn (H.graph_scalar (f := (capArrays 𝓣 σ).H θ) H.slices_incoming fun _ _ => rfl) 2
  rw [H.cap_rows,capEnergy,h₁,h₁,h₂,h₂,h₃,h₄,h₅,F.shear_eq]
  rfl

end Graph

end Inputs.FaceLink

end Curvature.Strategy.Provisional
