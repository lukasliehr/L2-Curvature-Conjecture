import Curvature.Coulomb.Restart.Overlap.Result
import Curvature.Terminal.FermiWindow
import Curvature.Terminal.ShortOverlap.Initial
import Curvature.Terminal.ShortOverlap.OldCoulomb

/-!
# Agreement for a short Fermi interval with small old norms

Lemma `st:fd198-2:short-overlap`. Take a coefficient record on `[s,u]` with the constants
`ν,Λ,C_S,K,C_A,H` and `s < T < u`. Let `e` be a smooth adapted Coulomb frame on `[s,T)` for the
product of the record, with bounded columns at `s` and `D_x e(s) ∈ H^q(dx)` for all q. Put
`J_S = 1 + C_S^{3/2}`, `C_* = 2(J_S + 1)`, `θ = η₀(C_S,K,C_*)` and `C = 20(1+C_S)(1+H)³`. If
`C(u-s) ≤ min(log 2, θ)` and the connection arrays of `e` satisfy `sup (‖A‖₂ + ‖dA‖₂) ≤ θ` and
`sup ‖A₀‖₄ < ∞` on `[s,T)`, then the Fermi transport of `e(s)` on `[s,u]` and its normalized
logarithm give a framed interval whose frame agrees with `e` on `[s,T)`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint)
open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb (Frame Mat₃ differential frameArray length windowThreshold)
open Coulomb.Buffer (transportCost)
open Coulomb.BufferData (IsFermi)
open Coulomb.Overlap (crossingConstant crossingConstant_pos crossingTolerance fermi_overlap
  maximal_shorter prior shorter tolerance_le_half tolerance_pos)
open Coulomb.Restart (spatialArray)
open FermiWindow (rotated)
open Harmonic (X volumeMeasure)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open ShortOverlap (setting_coulomb shape_trace slab_sobolev transport_bound)
open Sobolev (Gradient classicalGradient)
open Temporal (Leaf)

local notation "A" => Optical.NormalizedPhase.Interval.model

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe v

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {s u T : ℝ} {c : WindowConstants}

namespace CoefficientWindow

variable (R : CoefficientWindow C d s u c)

/-- The product of the record is maximal. -/
theorem slab_maximal : ∀ p ∈ R.slab.slab, shapeTrace R.slab p = 0 := fun p hp =>
  (shape_trace (P := R.slab) ⟨p.1, hp.1⟩ p.2).trans (R.buffer.maximal p.1 hp.1 p.2)

/-- The product of the record over `[s,T)`. -/
def priorSlab (hT : T ∈ Ioo s u) : SlabMetric (prior hT.1) :=
  shorter R.slab fun _ ht => ⟨ht.1, ht.2.le.trans hT.2.le⟩

/-- The connection setting of `(T,e₁,e₂,e₃)` for a smooth orthonormal frame e of the slices over
`[s,T)`. -/
abbrev priorSetting (hT : T ∈ Ioo s u) {e : Fin 3 → Event → X}
    (he : SlabFrame (R.priorSlab hT) e) :
    Connection.Setting A (R.priorSlab hT).field (cutClock (prior hT.1)) :=
  he.setting (maximal_shorter R.slab _ R.slab_maximal)

/-- **Lemma** `st:fd198-2:short-overlap`. The constant is `C = 20(1+C_S)(1+H)³` and
`θ = η₀(C_S,K,C_*)` with `C_* = 2(2 + C_S^{3/2})`. The Fermi transport G of the initial columns of
the old frame e, followed by its normalized rotation, is a framed interval on `[s,u]` with a smooth
adapted Coulomb frame, and this frame equals e on `[s,T)`. -/
theorem short_overlap (hT : T ∈ Ioo s u) {e : Fin 3 → Event → X}
    (he : SlabFrame (R.priorSlab hT) e)
    (hc : ∀ z ∈ (R.priorSlab hT).slab, ∀ j l, coulombSum (R.priorSlab hT) e j l z = 0)
    (hb : ∃ B, ∀ y, ‖frameArray fun i => e i (s,y)‖ ≤ B)
    (hD : ∀ q, ∃ v : Connection.Buffer.H q (Gradient 3 Mat₃), Connection.Buffer.H.value q v
      =ᵐ[volume] classicalGradient fun y => frameArray fun i => e i (s,y))
    (hh : transportCost c.C_S c.H * (u - s) ≤ min (Real.log 2) (crossingTolerance c.C_S c.K))
    (hA : ⨆ r : prior hT.1,
      (eLpNorm (spatialArray (R.priorSetting hT he) (slice r)) 2
          (volumeMeasure (Coulomb.Leaf.riemannian (R.priorSlab hT) r)) +
        eLpNorm (length (Coulomb.Leaf.riemannian (R.priorSlab hT) r)
          (differential (spatialArray (R.priorSetting hT he) (slice r)))) 2
            (volumeMeasure (Coulomb.Leaf.riemannian (R.priorSlab hT) r))) ≤
      ENNReal.ofReal (crossingTolerance c.C_S c.K))
    (hA₀ : ⨆ r : prior hT.1, eLpNorm (fun y : X => (R.priorSetting hT he).temporalA (slice r y)) 4
      (volumeMeasure (Coulomb.Leaf.riemannian (R.priorSlab hT) r)) < ⊤) :
    ∃ (G : Fin 3 → Event → X) (hG : R.IsSpatialFrame G),
      let W := R.frameWindow hG
      (IsFermi R.buffer (fun i y => e i (s,y)) G ∧
        ∀ G', IsFermi R.buffer (fun i y => e i (s,y)) G' →
          ∀ i, ∀ r ∈ Icc s u, ∀ y, G' i (r,y) = G i (r,y)) ∧
      (∃ w : FramedWindow R.slab (rotated W) s u, w.F = G ∧
        ∀ r y, w.φ (r,y) = (W.leafLogarithm r).representative y) ∧
      ((∀ j, Optical.Slab.Smooth (Icc s u) (rotated W j)) ∧ ∀ z ∈ R.slab.slab,
        ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = R.slab.T z ∧
          (∀ j : Fin 3, b j.succ = (0,rotated W j z)) ∧
          Observer.LorentzFrame (R.slab.metric z).toBilinForm b 0) ∧
      ∀ r ∈ Ico s T, ∀ (y : X) (j : Fin 3), rotated W j (r,y) = e j (r,y) := by
  have hs : s ∈ Icc s u := left_mem_Icc.mpr R.lt.le
  have hC := c.one_le_S
  have hθ : 0 < crossingTolerance c.C_S c.K := tolerance_pos hC (crossingConstant_pos hC)
  let r₀ : prior hT.1 := ⟨s, left_mem_Ico.mpr hT.1⟩
  have h₀ : Frame (LowReference.chartMetric d C.x s) fun i y => e i (s,y) := he.leaf r₀
  have hN : R.rotationalNorm ⟨s,hs⟩ (fun i y => e i (s,y)) ≤
      (1 + c.C_S ^ (3 / 2 : ℝ)) * crossingTolerance c.C_S c.K :=
    slab_sobolev he (maximal_shorter R.slab _ R.slab_maximal) r₀
      (Coulomb.Leaf.induced (R.priorSlab hT) r₀) (Coulomb.Leaf.riemannian (R.priorSlab hT) r₀)
        (R.buffer.isSlice hs) (R.buffer.sobolev s hs) hθ.le
          (tolerance_le_half.trans (by norm_num)) ((le_iSup (fun r : prior hT.1 =>
            eLpNorm (spatialArray (R.priorSetting hT he) (slice r)) 2
              (volumeMeasure (Coulomb.Leaf.riemannian (R.priorSlab hT) r)) +
            eLpNorm (length (Coulomb.Leaf.riemannian (R.priorSlab hT) r)
              (differential (spatialArray (R.priorSetting hT he) (slice r)))) 2
                (volumeMeasure (Coulomb.Leaf.riemannian (R.priorSlab hT) r))) r₀).trans hA)
  have hγ := transport_bound (K := c.K) hC hh
  obtain ⟨G,hG,h₁,h₂,h₃,h₄,-⟩ := R.fermi_window h₀ hb hD hN hγ
  refine ⟨G,hG,h₁,h₂,h₃,fun r hr y j => ?_⟩
  have hW (t : ℝ) (ht : t ∈ Icc s u) :
      (R.frameWindow hG).connectionNorm ht ≤ windowThreshold c.C_S c.K :=
    (frameWindow_norm hG ht).trans_le ((h₄ t ht).trans hγ)
  exact (fermi_overlap (crossingConstant_pos hC) (R.frameWindow hG) hT R.slab_maximal hW he
    ((setting_coulomb he _).mpr hc) (h₁.1.fermi R.lt) (fun i x => h₁.1.initial i x)
      ⟨hθ.le, le_rfl⟩ hA hA₀).1 r hr j y

end CoefficientWindow
end Curvature.Terminal
