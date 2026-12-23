import Curvature.Strategy.Provisional.Rows
import Curvature.Strategy.RowAgreement.Rays

/-!
# The rows on a common positive prefix

Two transported data agree on `[0,r]` if the lapses, the slice metrics and the signed phases have
the same values there in the normal coordinates. For `r > 0` the optical fields, the screen lengths,
the section areas, the bulk measures `n dt dA_t` and the rays are then the same on `[0,r]`. So the
three rows on every face agree. For `r = 0` the lapse does not matter, and the second forms of the
initial slices are part of the hypothesis.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.RowAgreement

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaP nablaL joint_chi joint_zeta)
open Optical
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.AngularGeometry.PositivePhase
open Optical.NormalData (Event Sign)
open Provisional

variable {S S' : ℝ}

/-- Two transported data with the same clock, slice metrics, signed phases and initial second form
on the common prefix `[0,r]`, in the same normal labels. For `r > 0` the lapses agree on the prefix
as well, that is, the two spacetime metrics agree. -/
structure PrefixAgree (T : TransportedDatum S) (T' : TransportedDatum S') (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  left : r ≤ S
  right : r ≤ S'
  lapse : 0 < r → ∀ t ∈ Icc 0 r, ∀ x : Space, T.slab.n (t,x) = T'.slab.n (t,x)
  metric : ∀ t ∈ Icc 0 r, T.slab.h t = T'.slab.h t
  second : ∀ x : Space, T.slab.k (0,x) = T'.slab.k (0,x)
  phase : ∀ (σ : Sign), ∀ t ∈ Icc 0 r, ∀ (x : Space) (θ : Sphere), T.v σ (t,x) θ = T'.v σ (t,x) θ

namespace PrefixAgree

variable {T : TransportedDatum S} {T' : TransportedDatum S'} {r : ℝ} {p : Event} {k : ℕ}

theorem symm (h : PrefixAgree T T' r) : PrefixAgree T' T r where
  nonneg := h.nonneg
  left := h.right
  right := h.left
  lapse h₀ t ht x := (h.lapse h₀ t ht x).symm
  metric t ht := (h.metric t ht).symm
  second x := (h.second x).symm
  phase σ t ht x θ := (h.phase σ t ht x θ).symm

/-- On a positive prefix the initial second forms agree, since they are determined by the lapse and
the slice metrics. -/
theorem of_pos (h₀ : 0 < r) (hr : r ≤ S) (hr' : r ≤ S')
    (hn : ∀ t ∈ Icc 0 r, ∀ x : Space, T.slab.n (t,x) = T'.slab.n (t,x))
    (hg : ∀ t ∈ Icc 0 r, T.slab.h t = T'.slab.h t)
    (hv : ∀ (σ : Sign), ∀ t ∈ Icc 0 r, ∀ (x : Space) (θ : Sphere),
      T.v σ (t,x) θ = T'.v σ (t,x) θ) : PrefixAgree T T' r where
  nonneg := h₀.le
  left := hr
  right := hr'
  lapse _ := hn
  metric := hg
  second x := SlabAgree.k_eq (I := Time.Domain.closedInterval h₀)
    ⟨Icc_subset_Icc_right hr,Icc_subset_Icc_right hr',hn,hg⟩ (p := (0,x)) (left_mem_Icc.mpr h₀.le)
  phase := hv

variable (h : PrefixAgree T T' r) (h₀ : 0 < r) (σ : Sign) (θ : Sphere) (c : ℝ)
include h h₀

theorem phaseAgree : PhaseAgree (Time.Domain.closedInterval h₀) (T.phase σ) (T'.phase σ) where
  left := Icc_subset_Icc_right h.left
  right := Icc_subset_Icc_right h.right
  lapse := h.lapse h₀
  metric := h.metric
  phase t ht x θ _ := congrArg Neg.neg (h.phase σ t ht x θ)

section Fields
variable (hp : p.1 ∈ Icc 0 r)
include hp

theorem jet_eq : (T.phase σ).jet p θ = (T'.phase σ).jet p θ :=
  (h.phaseAgree h₀ σ).jet_eq hp (mem_univ θ)

theorem size_eq (F : (ℝ × Space) [×k]→L[ℝ] ℝ) :
    (T.phase σ).size p θ F = (T'.phase σ).size p θ F :=
  (h.phaseAgree h₀ σ).size_eq hp (mem_univ θ) F

theorem chi_eq : chiField T σ θ p = chiField T' σ θ p :=
  congrArg (fun j : Jet (ℝ × Space) => two j.chi) (h.jet_eq h₀ σ θ hp)

theorem zeta_eq : zetaField T σ θ p = zetaField T' σ θ p :=
  congrArg (fun j : Jet (ℝ × Space) => one j.zeta) (h.jet_eq h₀ σ θ hp)

theorem kappaBar_eq : kappaBarField T σ θ p = kappaBarField T' σ θ p :=
  congrArg (fun j : Jet (ℝ × Space) => one j.U) (h.jet_eq h₀ σ θ hp)

theorem defect_eq : defectField T σ θ p = defectField T' σ θ p :=
  congrArg (fun j : Jet (ℝ × Space) => Dispersive.Rays.scalar _ j.d) (h.jet_eq h₀ σ θ hp)

theorem trace_eq : PhaseSlab.tau (T.phase σ) p θ = PhaseSlab.tau (T'.phase σ) p θ :=
  (h.phaseAgree h₀ σ).tau_eq hp (mem_univ θ)

theorem b_eq : T.b σ p θ = T'.b σ p θ := by
  rw [← T.phase_b (σ := σ) (θ := θ) ⟨hp.1,hp.2.trans h.left⟩,
    ← T'.phase_b (σ := σ) (θ := θ) ⟨hp.1,hp.2.trans h.right⟩]
  exact (h.phaseAgree h₀ σ).b_eq hp (mem_univ θ)

/-- The ray velocities agree. -/
theorem velocity_eq : rayVelocity T σ θ p = rayVelocity T' σ θ p := by
  have h₁ := (h.phaseAgree h₀ σ).N_eq hp (mem_univ θ)
  rw [T.phase_N ⟨hp.1,hp.2.trans h.left⟩,T'.phase_N ⟨hp.1,hp.2.trans h.right⟩] at h₁
  have h₂ : T.V σ p θ = T'.V σ p θ := congrArg Prod.snd h₁
  have h₃ : T.slab.n p = T'.slab.n p := h.lapse h₀ p.1 hp p.2
  rw [rayVelocity,rayVelocity,h₂,h₃]

end Fields

/-! ### Measures and norms -/

theorem faceArea_eq {t : ℝ} (ht : t ∈ Icc 0 r) : faceArea T σ θ c t = faceArea T' σ θ c t :=
  (h.phaseAgree h₀ σ).sectionArea_eq ht (mem_univ θ) (-c)

theorem faceMeasure_eq : faceMeasure T σ θ c r = faceMeasure T' σ θ c r := by
  have h₁ : (PhaseSlab.face (T.phase σ) (-c) θ).restrict (Icc 0 r ×ˢ univ) =
      (PhaseSlab.face (T'.phase σ) (-c) θ).restrict (Icc 0 r ×ˢ univ) :=
    (h.phaseAgree h₀ σ).face_eq (mem_univ θ) (-c)
  rw [faceMeasure,faceMeasure,h₁]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (box_measurable r)] with p hp
  exact congrArg ENNReal.ofReal (h.lapse h₀ p.1 hp.1 p.2)

variable {F F' : SlotField k}

theorem bulkNorm_eq (hF : ∀ p : Event, p.1 ∈ Icc 0 r → F p = F' p) (q : ℝ≥0∞) :
    bulkNorm T σ θ c r q F = bulkNorm T' σ θ c r q F' := by
  rw [bulkNorm,bulkNorm,h.faceMeasure_eq h₀]
  refine eLpNorm_congr_ae ?_
  filter_upwards [faceMeasure_ae T' σ θ c (r := r)] with p hp
  rw [hF p hp.2.1,h.size_eq h₀ σ θ hp.2.1]

theorem capNorm_eq (hF : ∀ p : Event, p.1 ∈ Icc 0 r → F p = F' p) (q : ℝ≥0∞) :
    capNorm T σ θ c q F = capNorm T' σ θ c q F' := by
  have hz : (0:ℝ) ∈ Icc 0 r := left_mem_Icc.mpr h₀.le
  rw [capNorm,capNorm,h.faceArea_eq h₀ σ θ c hz]
  refine congrArg (fun f : Space → ℝ => eLpNorm f q (faceArea T' σ θ c 0)) (funext fun x => ?_)
  rw [hF (0,x) hz,h.size_eq h₀ σ θ (p := (0,x)) hz]

/-- The first energies of two jointly smooth fields which agree on the prefix. -/
theorem faceEnergy_eq {A A' : Event → Sphere → (ℝ × Space) [×k]→L[ℝ] ℝ}
    (hA : (T.phase σ).JointTensor A) (hA' : (T'.phase σ).JointTensor A')
    (he : ∀ p : Event, p.1 ∈ Icc 0 r → A p θ = A' p θ) :
    faceEnergy T σ θ c r (fun q => A q θ) = faceEnergy T' σ θ c r fun q => A' q θ := by
  have hP := h.phaseAgree h₀ σ
  have h₁ : ∀ p : Event, p.1 ∈ Icc 0 r → nablaP (T.phase σ) θ (fun q => A q θ) p =
      nablaP (T'.phase σ) θ (fun q => A' q θ) p := fun p hp =>
    hP.nablaP_eq hp (mem_univ θ) hA hA' fun t ht x => he (t,x) ht
  have h₂ : ∀ p : Event, p.1 ∈ Icc 0 r → nablaL (T.phase σ) θ (fun q => A q θ) p =
      nablaL (T'.phase σ) θ (fun q => A' q θ) p := fun p hp =>
    hP.nablaL_eq hp (mem_univ θ) hA hA' fun t ht x => he (t,x) ht
  rw [faceEnergy,faceEnergy,h.bulkNorm_eq h₀ σ θ c he,h.bulkNorm_eq h₀ σ θ c h₁,
    h.bulkNorm_eq h₀ σ θ c h₂,h.capNorm_eq h₀ σ θ c he,h.capNorm_eq h₀ σ θ c he]

omit h₀ in
theorem pointSup_eq {m m' : Event → ℝ} (hm : ∀ p : Event, p.1 ∈ Icc 0 r → m p = m' p) :
    pointSup T σ θ c r m = pointSup T' σ θ c r m' := by
  refine iSup_congr fun p => ?_
  by_cases hp : p.1 ∈ Icc 0 r
  · have h₁ : p ∈ faceSet T σ θ c r ↔ p ∈ faceSet T' σ θ c r := by
      change _ ∧ _ ↔ _ ∧ _
      rw [h.phase σ p.1 hp p.2 θ]
    rw [hm p hp]
    exact iSup_congr_Prop h₁ fun _ => rfl
  · rw [iSup_neg fun q => hp q.1,iSup_neg fun q => hp q.1]

/-! ### Rays -/

variable {Q Q' : ℝ}

/-- Each ray of the first datum agrees on the prefix with a ray of the second one. -/
theorem exists_ray (hQ : RayBounds T' Q) {γ : ℝ → Space} (hγ : IsRay T σ θ c γ) :
    ∃ γ', IsRay T' σ θ c γ' ∧ EqOn γ' γ (Icc 0 r) := by
  obtain ⟨F,G,hF⟩ := hQ.exists_flow σ θ
  have hz : (0:ℝ) ∈ Icc 0 r := left_mem_Icc.mpr h₀.le
  have hr : IsRay T' σ θ c fun t => F (t,γ 0) := by
    refine ⟨?_,hF.solution (γ 0)⟩
    rw [hF.initial,← h.phase σ 0 hz (γ 0) θ]
    exact hγ.initial
  refine ⟨_,hr,hQ.trajectory_unique σ θ h₀ h.right (hF.initial _) (fun t ht => ?_) fun t ht => ?_⟩
  · exact (hr.velocity t ⟨ht.1,ht.2.trans h.right⟩).mono (Icc_subset_Icc_right h.right)
  · rw [← h.velocity_eq h₀ σ θ (p := (t,γ t)) ht]
    exact (hγ.velocity t ⟨ht.1,ht.2.trans h.left⟩).mono (Icc_subset_Icc_right h.left)

private theorem rayNorm_le (hQ : RayBounds T' Q)
    (hF : ∀ p : Event, p.1 ∈ Icc 0 r → F p = F' p) :
    rayNorm T σ θ c r F ≤ rayNorm T' σ θ c r F' := by
  refine iSup₂_le fun γ hγ => ?_
  obtain ⟨γ',hγ',he⟩ := h.exists_ray h₀ σ θ c hQ hγ
  refine le_iSup₂_of_le γ' hγ' (le_of_eq (eLpNorm_congr_ae ?_))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [he ht,hF (t,γ t) ht,h.size_eq h₀ σ θ (p := (t,γ t)) ht]

theorem rayNorm_eq (hQ : RayBounds T Q) (hQ' : RayBounds T' Q')
    (hF : ∀ p : Event, p.1 ∈ Icc 0 r → F p = F' p) :
    rayNorm T σ θ c r F = rayNorm T' σ θ c r F' :=
  le_antisymm (h.rayNorm_le h₀ σ θ c hQ' hF)
    (h.symm.rayNorm_le h₀ σ θ c hQ fun p hp => (hF p hp).symm)

/-! ### The rows -/

/-- The three rows on every face agree on a positive prefix. -/
theorem rows_eq (hQ : RayBounds T Q) (hQ' : RayBounds T' Q') :
    rayRow T σ θ c r = rayRow T' σ θ c r ∧ supremumRow T σ θ c r = supremumRow T' σ θ c r ∧
      shearRow T σ θ c r = shearRow T' σ θ c r := by
  have hP := h.phaseAgree h₀ σ
  have hχ : ∀ p : Event, p.1 ∈ Icc 0 r → chiField T σ θ p = chiField T' σ θ p :=
    fun p hp => h.chi_eq h₀ σ θ hp
  have hζ : ∀ p : Event, p.1 ∈ Icc 0 r → zetaField T σ θ p = zetaField T' σ θ p :=
    fun p hp => h.zeta_eq h₀ σ θ hp
  refine ⟨?_,?_,?_⟩
  · rw [rayRow,rayRow,h.rayNorm_eq h₀ σ θ c hQ hQ' hχ,h.rayNorm_eq h₀ σ θ c hQ hQ' hζ,
      h.rayNorm_eq h₀ σ θ c hQ hQ' fun p hp => h.defect_eq h₀ σ θ hp,
      h.rayNorm_eq h₀ σ θ c hQ hQ' fun p hp => h.kappaBar_eq h₀ σ θ hp]
  · have h₁ : faceEnergy T σ θ c r (chiField T σ θ) = faceEnergy T' σ θ c r (chiField T' σ θ) :=
      h.faceEnergy_eq h₀ σ θ c joint_chi joint_chi hχ
    have h₂ : faceEnergy T σ θ c r (zetaField T σ θ) = faceEnergy T' σ θ c r (zetaField T' σ θ) :=
      h.faceEnergy_eq h₀ σ θ c joint_zeta joint_zeta hζ
    rw [supremumRow,supremumRow,h₁,h₂,h.pointSup_eq σ θ c fun p hp => h.trace_eq h₀ σ θ hp,
      h.pointSup_eq σ θ c fun p hp => congrArg (· - 1) (h.b_eq h₀ σ θ hp)]
  · have h₁ : ∀ p : Event, p.1 ∈ Icc 0 r → nablaP (T.phase σ) θ (chiField T σ θ) p =
        nablaP (T'.phase σ) θ (chiField T' σ θ) p := fun p hp =>
      hP.nablaP_eq hp (mem_univ θ) joint_chi joint_chi
        fun t ht x => hχ (t,x) ht
    have h₂ : ∀ p : Event, p.1 ∈ Icc 0 r → nablaL (T.phase σ) θ (chiField T σ θ) p =
        nablaL (T'.phase σ) θ (chiField T' σ θ) p := fun p hp =>
      hP.nablaL_eq hp (mem_univ θ) joint_chi joint_chi
        fun t ht x => hχ (t,x) ht
    rw [shearRow,shearRow,h.bulkNorm_eq h₀ σ θ c hχ,h.bulkNorm_eq h₀ σ θ c h₁,
      h.bulkNorm_eq h₀ σ θ c h₂]

/-- The three running rows agree on a positive prefix. -/
theorem runningRow_pos (hQ : RayBounds T Q) (hQ' : RayBounds T' Q') (i : Fin 3) :
    runningRow T i r = runningRow T' i r := by
  refine iSup_congr fun σ => iSup_congr fun θ => iSup_congr fun c => ?_
  have hr := h.rows_eq h₀ σ θ c hQ hQ'
  fin_cases i
  exacts [hr.1,hr.2.1,hr.2.2]

end PrefixAgree

end Curvature.Strategy.RowAgreement
