import Curvature.Registration.Crossing.Common.Interior
import Curvature.Registration.Crossing.Common.Layer

/-!
# A single smooth inverse around a compact registered cap

For `sc:registration:crossing-cap`, shrink the physical source to a
prescribed neighbourhood where the reference map has open local
inverses and strictly negative reference time. The resulting inverse
agrees with the old lift on a uniform upper layer.
-/

open Filter Metric Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Model)

local notation "A" => 𝓘(ℝ,Model)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure CommonInverse (I : ModelWithCorners ℝ E H) (t : M → ℝ)
    (Y : M → Einstein.X) (U₁ : Set Einstein.X) (b T : ℝ) (R : ℝ → ℝ)
    (ψ : Model → M) (ψb : X → M) (W : Set M) (e : OpenPartialHomeomorph M Model) : Prop where
  eq : ⇑e = coordinates t Y
  subset : e.source ⊆ W
  interior : ∀ p ∈ e.source, I.IsInteriorPoint p
  forward : ContMDiffOn I A ∞ (coordinates t Y) e.source
  inverse : ContMDiffOn A I ∞ e.symm e.target
  localY : ∀ p ∈ e.source, IsLocalDiffeomorphAt I B ∞ Y p
  past : ∀ p ∈ e.source, Y p ∈ U₁ ∧ Y p 0 < 0
  cap : ∀ x ∈ closedBall (0:X) (R b), (b,x) ∈ e.target ∧ e.symm (b,x) = ψb x
  upper : ∃ ε : ℝ, 0 < ε ∧ b+ε < T ∧ ∀ z : Model, z.1 ∈ Ioo b (b+ε) →
    ‖z.2‖ < R z.1 → z ∈ e.target ∧ e.symm z = ψ z

variable {I : ModelWithCorners ℝ E H} {t : M → ℝ} {Y : M → Einstein.X}
    {U₁ : Set Einstein.X} {b T : ℝ} {R : ℝ → ℝ} {ψ : Model → M} {ψb : X → M}
    {W : Set M} {e : OpenPartialHomeomorph M Model}

namespace CommonInverse
variable (h : CommonInverse I t Y U₁ b T R ψ ψb W e)
include h

theorem right {z : Model} (hz : z ∈ e.target) : coordinates t Y (e.symm z) = z := by
  rw [← h.eq,e.right_inv hz]

theorem time {z : Model} (hz : z ∈ e.target) : t (e.symm z) = z.1 :=
  congrArg Prod.fst (h.right hz)

theorem space {z : Model} (hz : z ∈ e.target) : spatial Y (e.symm z) = z.2 :=
  congrArg Prod.snd (h.right hz)

theorem cap_image : Gauge.cap b (R b) ⊆ Einstein.spacetime.symm ⁻¹' e.target :=
  cap_subset_coordinates fun x hx => (h.cap x hx).1

theorem box (hR : ContinuousAt R b) (hr : 0 < R b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Model, |z.1-b| ≤ δ →
      ‖z.2‖ ≤ max (R b) (R z.1) → z ∈ e.target :=
  expanding_box hR hr e.open_target (fun x hx => (h.cap x hx).1)

theorem cap_source {x : X} (hx : x ∈ closedBall (0:X) (R b)) : ψb x ∈ e.source := by
  rw [← (h.cap _ hx).2]
  exact e.map_target (h.cap _ hx).1

theorem sectionOn {D : Set Model} (hD : D ⊆ e.target) (hY : Continuous Y) :
    SectionOn t Y e.symm (fun z => Y (e.symm z) 0) D := by
  have hc := e.continuousOn_symm.mono hD
  refine ⟨hc,(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).continuous.comp_continuousOn
    (hY.comp_continuousOn hc),fun _ hz => h.time (hD hz),fun z hz => ?_⟩
  have he : Einstein.spacePart (Y (e.symm z)) = z.2 := h.space (hD hz)
  exact (Einstein.point_spacePart _).symm.trans (congrArg (Einstein.point _) he)

theorem localF {p : M} (hp : p ∈ e.source) :
    IsLocalDiffeomorphAt I A ∞ (coordinates t Y) p := by
  have hf : ContMDiffOn I A ∞ e e.source := by rw [h.eq]; exact h.forward
  exact ⟨{ __ := e, contMDiffOn_toFun := hf, contMDiffOn_invFun := h.inverse },
    hp,fun _ _ => congrFun h.eq.symm _⟩

end CommonInverse

theorem common_inverse [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]
    (hT : b < T) (hR : ContinuousAt R b) (hr : 0 < R b)
    (hf : ContMDiff I A ∞ (coordinates t Y)) (hY : ContMDiff I B ∞ Y)
    (hu : IsOpen U₁) (hw : IsOpen W)
    (hc : ContinuousOn ψb (closedBall (0:X) (R b)))
    (hs : ∀ x ∈ closedBall (0:X) (R b), ψb x ∈ W ∧ I.IsInteriorPoint (ψb x) ∧
      coordinates t Y (ψb x) = (b,x) ∧ Y (ψb x) ∈ U₁ ∧ Y (ψb x) 0 < 0 ∧
      (mfderiv I A (coordinates t Y) (ψb x)).IsInvertible ∧
      (mfderiv I B Y (ψb x)).IsInvertible)
    (hl : Tendsto (fun s => ψ (s,0)) (𝓝[>] b) (𝓝 (ψb 0)))
    (hψ : ContinuousOn ψ (graphDomain b T R))
    (hF : ∀ z ∈ graphDomain b T R, coordinates t Y (ψ z) = z) :
    ∃ e, CommonInverse I t Y U₁ b T R ψ ψb W e := by
  let K := ψb '' closedBall (0:X) (R b)
  let L := {p | IsLocalDiffeomorphAt I B ∞ Y p}
  let D := (W ∩ I.interior M) ∩ (L ∩ Y ⁻¹' (U₁ ∩ {y | y 0 < 0}))
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hc
  have hL : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨c,hp,he⟩
    exact mem_of_superset (c.open_source.mem_nhds hp) (fun _ h => ⟨c,h,he⟩)
  have ht : IsOpen {y : Einstein.X | y 0 < 0} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).continuous continuous_const
  have hD : IsOpen D := (hw.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))).inter
    (hL.inter ((hu.inter ht).preimage hY.continuous))
  have hsub : K ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨h₁,h₂,_,h₃,h₄,_,h₅⟩ := hs x hx
    exact ⟨⟨h₁,h₂⟩,interior_local_inverse h₂ hY h₅,h₃,h₄⟩
  have hi : InjOn (coordinates t Y) K := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [(hs x hx).2.2.1,(hs y hy).2.2.1] at he
    exact congrArg ψb (congrArg Prod.snd he)
  have hd : ∀ p ∈ K, IsLocalDiffeomorphAt I A ∞ (coordinates t Y) p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,h₂,_,_,_,h₃,_⟩ := hs x hx
    exact interior_local_inverse h₂ hf h₃
  letI : Nonempty M := ⟨ψb 0⟩
  obtain ⟨e,he,hk,hd',hf',hg⟩ := compact_partial hD hK hsub hi hd
  have hcap (x) (hx : x ∈ closedBall (0:X) (R b)) :
      (b,x) ∈ e.target ∧ e.symm (b,x) = ψb x := by
    have hm := hk (mem_image_of_mem ψb hx)
    have ha : e (ψb x) = (b,x) := (congrFun he _).trans (hs _ hx).2.2.1
    rw [← ha]
    exact ⟨e.map_source hm,e.left_inv hm⟩
  refine ⟨e,he,fun _ hx => (hd' hx).1.1,fun _ hx => (hd' hx).1.2,hf',hg,
    fun _ hx => (hd' hx).2.1,fun _ hx => (hd' hx).2.2,hcap,?_⟩
  exact upper_agreement hT hR hr (fun x hx => (hcap x hx).1)
    (hk (mem_image_of_mem ψb (mem_closedBall_self hr.le))) hl hψ
    (fun z hz => (congrFun he _).trans (hF z hz))

end Curvature.Registration
