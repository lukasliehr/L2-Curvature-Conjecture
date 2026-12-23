import Curvature.Terminal.FrameCover.Spacetime
import Curvature.Terminal.ReferenceBuffer.InitialChart

/-!
# The adapted Coulomb frame on one closed interval

Step 2 of the proof of Theorem `st:a20-reference-buffer:main`, frame part. A framed interval over a
whole normal product `[0,a]` gives a framed product with one interval in its cover. For a
coefficient record on `[0,a]` of a development with labels `ℝ³`, the Fermi transport of the initial
frame `f₀` with its normalized logarithm gives a framed development whose frame starts at `f₀`,
provided `(N + C a) exp(C a) ≤ γ₀(C_S,K)` for a bound N of the initial rotational norm.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Bel (ChartPoint ChartSmooth)
open Coulomb (formField)
open Coulomb.Buffer (transportCost)
open Coulomb.InitialFrame (SmallDatum initialFrame)
open FrameCover (coulomb_framed coulomb_local exists_adapted rotated_orthonormal rotated_shorter
  rotated_smooth)
open Harmonic (X)
open NormalLapse.Product (G)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Restart.GraphSlab (interval)
open Strategy.NormalGraph (SpaceData)
open Temporal (Leaf)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

section Window

variable {a : ℝ} {ha : 0 < a} (P : SlabMetric (Time.Domain.closedInterval ha))
    (E : Fin 3 → Event → X)

open Classical in
/-- The unit normal with the given orthonormal spatial fields. -/
def windowBasis (z : ChartPoint) : Basis (Fin 4) ℝ ChartPoint :=
  if h : ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = P.T z ∧ (∀ j : Fin 3, b j.succ = (0,E j z)) ∧
      Observer.LorentzFrame (P.metric z).toBilinForm b 0
  then h.choose else finBasisOfFinrankEq ℝ ChartPoint
    (by simp [ChartPoint,Bel.ChartSpace,finrank_prod])

variable {P E} (w : FramedWindow P E 0 a)
include w

theorem window_basis {z : ChartPoint} (hz : z ∈ slab a) : windowBasis P E z 0 = P.T z ∧
    (∀ j : Fin 3, windowBasis P E z j.succ = (0,E j z)) ∧
      Observer.LorentzFrame (P.metric z).toBilinForm (windowBasis P E z) 0 := by
  have h : ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = P.T z ∧
      (∀ j : Fin 3, b j.succ = (0,E j z)) ∧ Observer.LorentzFrame (P.metric z).toBilinForm b 0 :=
    exists_adapted (P.n_pos hz) fun i j => rotated_orthonormal w.rotated rfl hz i j
  rw [windowBasis,dif_pos h]
  exact h.choose_spec

/-- The product over the whole interval with the frame of the framed interval. -/
def windowProduct : Framed a where
  n := P.n
  g := P.h
  frame := windowBasis P E
  length := ha
  n_pos hz := P.n_pos hz
  smooth_n := Connection.Temporal.slab_chart.mp P.smooth_n
  smooth_g := Connection.Temporal.slab_chart.mp P.smooth_h
  symmetric _ hz := P.h_symm hz
  positive hz := P.h_pos hz
  ortho _ hz := (window_basis w hz).2.2
  adapted _ hz := (window_basis w hz).1
  smooth_e i := by
    have h : Slab.Smooth (Icc 0 a)
        ((Fin.cons P.T (fun j z => (0,E j z)) : Fin 4 → Event → ChartPoint) i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Connection.Temporal.smooth_T P
      · exact Coulomb.slab_pair (Coulomb.slab_const 0) (rotated_smooth w.rotated j)
    refine Connection.Temporal.slab_chart.mp fun z hz => (h z hz).congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((window_basis w hy).1).symm
    · exact ((window_basis w hy).2.1 j).symm

/-- The spatial fields of the product are the given ones. -/
theorem window_spatial {z : ChartPoint} (hz : z ∈ slab a) (j : Fin 3) :
    spatialFrame (windowProduct w) j z = E j z :=
  congrArg Prod.snd ((window_basis w hz).2.1 j)

/-- The product satisfies the Coulomb condition, and one interval covers it. -/
def windowCover : FramedCover (windowProduct w) :=
  FramedInterval.cover
    { lt := ha
      subset := Subset.rfl
      F := w.F
      φ := w.φ
      rotated := rotated_shorter (P := P) Subset.rfl (fun _ _ => rfl) (fun _ _ => rfl) ha le_rfl
        (left_mem_Icc.mpr ha.le) (fun _ hz j => window_spatial w hz j) w.rotated }
    ((coulomb_framed _).mpr fun z hz j l => (coulomb_local (P := P)
      (Q := (windowProduct w).slabMetric) isOpen_univ rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i _ hy => window_spatial w hy.1 i) j l ⟨hz,mem_univ _⟩).trans (w.coulomb z hz j l))

end Window

section Record

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {a : ℝ} {ha : 0 < a} {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ}
    [∀ s : interval ha, ChartedSpace X (Leaf (interval ha).toDomain t s)]
    [∀ s : interval ha, IsManifold 𝓘(ℝ,X) ∞ (Leaf (interval ha).toDomain t s)]
    {g₀ k₀ : BilinearField 𝓘(ℝ,X) X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    {d : Development H.datum (𝓡∂ 4) (interval ha) g t ι F} {Λ₀ : ℝ}
    {hb : CartesianBounds g₀ k₀ Λ₀} {c : WindowConstants}
    (W : CoefficientWindow (H.initialCoordinates hb) d 0 a c)

/-- The lapse and the leaf metrics of the record in the labels `ℝ³`. -/
theorem label_fields (z : ChartPoint) :
    W.slab.n z = lapse A₄ g t (F z) ∧ W.slab.h z = G A₄ g F z.1 z.2 := by
  obtain ⟨h₁,h₂⟩ := W.slab_fields z
  exact ⟨h₁,h₂.trans (congrFun (induced_refl _) z.2)⟩

include W in
/-- **The Coulomb frame that starts at `f₀`.** Let N bound the rotational `H¹` norm of `f₀`, and
let `(N + C a) exp(C a) ≤ γ₀(C_S,K)` for `C = 20(1+C_S)(1+H)³`. Then the development has a smooth
adapted Coulomb frame with a framed cover, and its spatial part at time zero is `f₀`. -/
theorem framed_record (hs : SmallDatum g₀ (formField k₀)) {N : ℝ}
    (hN : let Γ := Coulomb.rotational hs.riemannian.toSmoothMetric (initialFrame g₀)
      Coulomb.normH1 hs.riemannian Γ (Coulomb.cov hs.riemannian.toSmoothMetric Γ) ≤ N)
    (hγ : (N + transportCost c.C_S c.H * a) * Real.exp (transportCost c.C_S c.H * a) ≤
      Coulomb.windowThreshold c.C_S c.K) :
    ∃ P : FramedDevelopment ha d, ∀ j x,
      spatialFrame P.product j (0,x) = initialFrame g₀ j x := by
  let C := H.initialCoordinates hb
  have e₁ : C.g = g₀ := induced_refl g₀
  have e₂ : C.k = k₀ := induced_refl k₀
  have hs' : SmallDatum C.g (formField C.k) := by
    rw [e₁,e₂]
    exact hs
  obtain ⟨f₁,f₂,f₃⟩ := record_frame W hs'
  obtain ⟨-,C_f,-,hf⟩ := Coulomb.InitialFrame.initial_frame
  obtain ⟨-,⟨-,-,-,-,-,b₁,-,b₂⟩,-⟩ := hf C.g (formField C.k) hs'
  have hN' : W.rotationalNorm ⟨0,left_mem_Icc.mpr W.lt.le⟩ (initialFrame C.g) ≤ N := by
    refine f₂.trans_le (Eq.trans_le ?_ hN)
    exact ((rotational_metric hs'.riemannian hs.riemannian e₁ _).1).trans (by rw [e₁])
  obtain ⟨G,hG,⟨hF,-⟩,⟨w,-,-⟩,-,-,hz⟩ := W.fermi_window f₁ ⟨C_f,b₂⟩ b₁ hN' (by rwa [sub_zero])
  let P := FramedDevelopment.ofLabels (hd := W.smooth) W.admissible (windowProduct w)
    (fun z _ => (label_fields W z).1) (fun z _ => (label_fields W z).2) (windowCover w)
  refine ⟨P,fun j x => ?_⟩
  have hx : ((0:ℝ),x) ∈ slab a := ⟨left_mem_Icc.mpr ha.le,mem_univ _⟩
  have h₁ : spatialFrame P.product j (0,x) = spatialFrame (windowProduct w) j (0,x) :=
    congrArg (fun b : Basis (Fin 4) ℝ ChartPoint => (b j.succ).2)
      (FramedDevelopment.ofLabels_product (hd := W.smooth) W.admissible (windowProduct w)
        (fun z _ => (label_fields W z).1) (fun z _ => (label_fields W z).2) (windowCover w) hx).2.2
  rw [h₁,window_spatial w hx,FermiWindow.rotated_apply,(hz f₃).2 x,NormedSpace.exp_zero]
  refine (Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans ?_
  · rw [Matrix.one_apply_ne hi,zero_smul]
  · rw [Matrix.one_apply_eq,one_smul]
    exact (hF.initial j x).trans (by rw [e₁])

end Record

end Curvature.Terminal.ReferenceBuffer
