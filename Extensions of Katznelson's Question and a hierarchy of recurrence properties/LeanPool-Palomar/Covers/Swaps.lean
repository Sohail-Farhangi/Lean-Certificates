module
public import Covers.Cuts

/-! The 58 heights from the printed order and adjacent swaps. Each edge has its own kernel-checked witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

def L0 : Level := ![-5,-4,-3,3,0,-2,-1,1,2,4,5]
def L1 : Level := ![-4,-5,-3,3,0,-2,-1,1,2,4,5]
def L2 : Level := ![-4,-5,-2,3,0,-3,-1,1,2,4,5]
def L3 : Level := ![-4,-5,-2,3,1,-3,-1,0,2,4,5]
def L4 : Level := ![-4,-5,-2,3,1,-3,0,-1,2,4,5]
def L5 : Level := ![-4,-5,-2,3,0,-3,1,-1,2,4,5]
def L6 : Level := ![-4,-5,-2,3,0,-3,2,-1,1,4,5]
def L7 : Level := ![-4,-5,-2,3,0,-3,2,-1,1,5,4]
def L8 : Level := ![-4,-5,-2,4,0,-3,2,-1,1,5,3]
def L9 : Level := ![-4,-5,-2,4,0,-3,3,-1,1,5,2]
def L10 : Level := ![-4,-5,-2,4,0,-3,3,-1,2,5,1]
def L11 : Level := ![-4,-5,-2,4,1,-3,3,-1,2,5,0]
def L12 : Level := ![-4,-5,-2,4,1,-3,3,0,2,5,-1]
def L13 : Level := ![-4,-5,-1,4,1,-3,3,0,2,5,-2]
def L14 : Level := ![-4,-5,-1,4,1,-2,3,0,2,5,-3]
def L15 : Level := ![-3,-5,-1,4,1,-2,3,0,2,5,-4]
def L16 : Level := ![-3,-4,-1,4,1,-2,3,0,2,5,-5]
def L17 : Level := ![-2,-4,-1,4,1,-3,3,0,2,5,-5]
def L18 : Level := ![-2,-3,-1,4,1,-4,3,0,2,5,-5]
def L19 : Level := ![-2,-3,-1,4,0,-4,3,1,2,5,-5]
def L20 : Level := ![-2,-3,0,4,-1,-4,3,1,2,5,-5]
def L21 : Level := ![-1,-3,0,4,-2,-4,3,1,2,5,-5]
def L22 : Level := ![-1,-3,0,4,-2,-4,3,2,1,5,-5]
def L23 : Level := ![-1,-3,0,3,-2,-4,4,2,1,5,-5]
def L24 : Level := ![-1,-3,0,2,-2,-4,4,3,1,5,-5]
def L25 : Level := ![-1,-3,0,2,-2,-4,5,3,1,4,-5]
def L26 : Level := ![-1,-3,0,2,-2,-4,5,4,1,3,-5]
def L27 : Level := ![-1,-3,0,3,-2,-4,5,4,1,2,-5]
def L28 : Level := ![-1,-3,0,3,-2,-4,5,4,2,1,-5]
def L29 : Level := ![-1,-3,1,3,-2,-4,5,4,2,0,-5]
def L30 : Level := ![0,-3,1,3,-2,-4,5,4,2,-1,-5]
def L31 : Level := ![0,-3,1,3,-1,-4,5,4,2,-2,-5]
def L32 : Level := ![0,-2,1,3,-1,-4,5,4,2,-3,-5]
def L33 : Level := ![0,-2,1,3,-1,-3,5,4,2,-4,-5]
def L34 : Level := ![0,-2,1,2,-1,-3,5,4,3,-4,-5]
def L35 : Level := ![0,-2,2,1,-1,-3,5,4,3,-4,-5]
def L36 : Level := ![1,-2,2,0,-1,-3,5,4,3,-4,-5]
def L37 : Level := ![1,-2,2,-1,0,-3,5,4,3,-4,-5]
def L38 : Level := ![1,-1,2,-2,0,-3,5,4,3,-4,-5]
def L39 : Level := ![1,-1,2,-3,0,-2,5,4,3,-4,-5]
def L40 : Level := ![1,-1,3,-3,0,-2,5,4,2,-4,-5]
def L41 : Level := ![2,-1,3,-3,0,-2,5,4,1,-4,-5]
def L42 : Level := ![2,-1,3,-3,1,-2,5,4,0,-4,-5]
def L43 : Level := ![2,0,3,-3,1,-2,5,4,-1,-4,-5]
def L44 : Level := ![2,0,3,-3,1,-1,5,4,-2,-4,-5]
def L45 : Level := ![2,1,3,-3,0,-1,5,4,-2,-4,-5]
def L46 : Level := ![2,1,3,-3,-1,0,5,4,-2,-4,-5]
def L47 : Level := ![2,1,4,-3,-1,0,5,3,-2,-4,-5]
def L48 : Level := ![3,1,4,-3,-1,0,5,2,-2,-4,-5]
def L49 : Level := ![3,2,4,-3,-1,0,5,1,-2,-4,-5]
def L50 : Level := ![3,2,4,-3,-1,1,5,0,-2,-4,-5]
def L51 : Level := ![3,2,4,-3,0,1,5,-1,-2,-4,-5]
def L52 : Level := ![4,2,3,-3,0,1,5,-1,-2,-4,-5]
def L53 : Level := ![4,3,2,-3,0,1,5,-1,-2,-4,-5]
def L54 : Level := ![5,3,2,-3,0,1,4,-1,-2,-4,-5]
def L55 : Level := ![5,4,2,-3,0,1,3,-1,-2,-4,-5]
def L56 : Level := ![5,4,3,-3,0,1,2,-1,-2,-4,-5]
def L57 : Level := ![5,4,3,-3,0,2,1,-1,-2,-4,-5]

theorem reverse : ∀ i, L57 i = -L0 i := by decide +kernel

set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

theorem step0 : Bi L0 L1 :=
  ⟨(crosses (l:=L0) (k:=0) (J:=![1,2,0,0,0,0,4,6,6,7,7]) (by decide +kernel)),
   (crosses (l:=L0) (k:=7) (J:=![0,0,10,0,11,10,0,0,0,0,0]) (by decide +kernel))⟩

theorem step1 : Bi L1 L2 :=
  ⟨(crosses (l:=L1) (k:=0) (J:=![2,12,0,0,0,0,4,6,6,7,7]) (by decide +kernel)),
   (crosses (l:=L1) (k:=7) (J:=![0,0,10,0,11,10,0,0,0,0,0]) (by decide +kernel))⟩

theorem step2 : Bi L2 L3 :=
  ⟨(crosses (l:=L3) (k:=0) (J:=![2,12,0,0,0,0,4,4,6,7,7]) (by decide +kernel)),
   (crosses (l:=L2) (k:=7) (J:=![0,0,10,0,11,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step3 : Bi L3 L4 :=
  ⟨(crosses (l:=L3) (k:=0) (J:=![2,12,0,0,0,0,4,4,6,7,7]) (by decide +kernel)),
   (crosses (l:=L3) (k:=7) (J:=![0,0,10,0,11,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step4 : Bi L4 L5 :=
  ⟨(crosses (l:=L4) (k:=0) (J:=![2,12,0,0,0,0,4,3,6,7,7]) (by decide +kernel)),
   (crosses (l:=L5) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step5 : Bi L5 L6 :=
  ⟨(crosses (l:=L5) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,7]) (by decide +kernel)),
   (crosses (l:=L5) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step6 : Bi L6 L7 :=
  ⟨(crosses (l:=L6) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,7]) (by decide +kernel)),
   (crosses (l:=L6) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step7 : Bi L7 L8 :=
  ⟨(crosses (l:=L8) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,6]) (by decide +kernel)),
   (crosses (l:=L7) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step8 : Bi L8 L9 :=
  ⟨(crosses (l:=L8) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,6]) (by decide +kernel)),
   (crosses (l:=L8) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step9 : Bi L9 L10 :=
  ⟨(crosses (l:=L9) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,6]) (by decide +kernel)),
   (crosses (l:=L9) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step10 : Bi L10 L11 :=
  ⟨(crosses (l:=L11) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,3]) (by decide +kernel)),
   (crosses (l:=L10) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step11 : Bi L11 L12 :=
  ⟨(crosses (l:=L11) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,3]) (by decide +kernel)),
   (crosses (l:=L11) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step12 : Bi L12 L13 :=
  ⟨(crosses (l:=L13) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,14]) (by decide +kernel)),
   (crosses (l:=L12) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step13 : Bi L13 L14 :=
  ⟨(crosses (l:=L14) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,2]) (by decide +kernel)),
   (crosses (l:=L13) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step14 : Bi L14 L15 :=
  ⟨(crosses (l:=L14) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,2]) (by decide +kernel)),
   (crosses (l:=L14) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step15 : Bi L15 L16 :=
  ⟨(crosses (l:=L15) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,12]) (by decide +kernel)),
   (crosses (l:=L15) (k:=7) (J:=![0,0,10,0,15,9,0,0,0,0,0]) (by decide +kernel))⟩

theorem step16 : Bi L16 L17 :=
  ⟨(crosses (l:=L16) (k:=0) (J:=![2,12,0,0,0,0,6,3,6,7,0]) (by decide +kernel)),
   (crosses (l:=L17) (k:=7) (J:=![0,0,10,0,15,16,0,0,0,0,0]) (by decide +kernel))⟩

theorem step17 : Bi L17 L18 :=
  ⟨(crosses (l:=L17) (k:=0) (J:=![14,12,0,0,0,0,6,3,6,7,0]) (by decide +kernel)),
   (crosses (l:=L18) (k:=7) (J:=![0,0,10,0,15,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step18 : Bi L18 L19 :=
  ⟨(crosses (l:=L18) (k:=0) (J:=![14,17,0,0,0,0,6,3,6,7,0]) (by decide +kernel)),
   (crosses (l:=L19) (k:=7) (J:=![0,0,10,0,19,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step19 : Bi L19 L20 :=
  ⟨(crosses (l:=L19) (k:=0) (J:=![14,17,0,0,0,0,6,6,6,7,0]) (by decide +kernel)),
   (crosses (l:=L19) (k:=7) (J:=![0,0,10,0,19,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step20 : Bi L20 L21 :=
  ⟨(crosses (l:=L20) (k:=0) (J:=![14,17,0,0,0,0,6,6,6,7,0]) (by decide +kernel)),
   (crosses (l:=L21) (k:=7) (J:=![0,0,19,0,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step21 : Bi L21 L22 :=
  ⟨(crosses (l:=L21) (k:=0) (J:=![20,17,0,0,0,0,6,6,6,7,0]) (by decide +kernel)),
   (crosses (l:=L21) (k:=7) (J:=![0,0,19,0,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step22 : Bi L22 L23 :=
  ⟨(crosses (l:=L22) (k:=0) (J:=![20,17,0,0,0,0,6,6,5,7,0]) (by decide +kernel)),
   (crosses (l:=L23) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step23 : Bi L23 L24 :=
  ⟨(crosses (l:=L23) (k:=0) (J:=![20,17,0,0,0,0,7,6,5,7,0]) (by decide +kernel)),
   (crosses (l:=L24) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step24 : Bi L24 L25 :=
  ⟨(crosses (l:=L24) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,7,0]) (by decide +kernel)),
   (crosses (l:=L24) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step25 : Bi L25 L26 :=
  ⟨(crosses (l:=L25) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,7,0]) (by decide +kernel)),
   (crosses (l:=L25) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step26 : Bi L26 L27 :=
  ⟨(crosses (l:=L27) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,5,0]) (by decide +kernel)),
   (crosses (l:=L26) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step27 : Bi L27 L28 :=
  ⟨(crosses (l:=L27) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,5,0]) (by decide +kernel)),
   (crosses (l:=L27) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step28 : Bi L28 L29 :=
  ⟨(crosses (l:=L29) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,20,0]) (by decide +kernel)),
   (crosses (l:=L28) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step29 : Bi L29 L30 :=
  ⟨(crosses (l:=L29) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,20,0]) (by decide +kernel)),
   (crosses (l:=L29) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step30 : Bi L30 L31 :=
  ⟨(crosses (l:=L31) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,17,0]) (by decide +kernel)),
   (crosses (l:=L30) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step31 : Bi L31 L32 :=
  ⟨(crosses (l:=L31) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,17,0]) (by decide +kernel)),
   (crosses (l:=L31) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step32 : Bi L32 L33 :=
  ⟨(crosses (l:=L33) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,0,0]) (by decide +kernel)),
   (crosses (l:=L32) (k:=7) (J:=![0,0,19,22,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step33 : Bi L33 L34 :=
  ⟨(crosses (l:=L33) (k:=0) (J:=![20,17,0,0,0,0,7,7,5,0,0]) (by decide +kernel)),
   (crosses (l:=L34) (k:=7) (J:=![0,0,19,24,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step34 : Bi L34 L35 :=
  ⟨(crosses (l:=L34) (k:=0) (J:=![20,17,0,0,0,0,7,7,7,0,0]) (by decide +kernel)),
   (crosses (l:=L34) (k:=7) (J:=![0,0,19,24,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step35 : Bi L35 L36 :=
  ⟨(crosses (l:=L35) (k:=0) (J:=![20,17,0,0,0,0,7,7,7,0,0]) (by decide +kernel)),
   (crosses (l:=L36) (k:=7) (J:=![0,0,24,26,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step36 : Bi L36 L37 :=
  ⟨(crosses (l:=L36) (k:=0) (J:=![25,17,0,0,0,0,7,7,7,0,0]) (by decide +kernel)),
   (crosses (l:=L36) (k:=7) (J:=![0,0,24,26,16,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step37 : Bi L37 L38 :=
  ⟨(crosses (l:=L37) (k:=0) (J:=![25,17,0,0,0,0,7,7,7,0,0]) (by decide +kernel)),
   (crosses (l:=L38) (k:=7) (J:=![0,0,24,28,26,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step38 : Bi L38 L39 :=
  ⟨(crosses (l:=L38) (k:=0) (J:=![25,27,0,0,0,0,7,7,7,0,0]) (by decide +kernel)),
   (crosses (l:=L38) (k:=7) (J:=![0,0,24,28,26,18,0,0,0,0,0]) (by decide +kernel))⟩

theorem step39 : Bi L39 L40 :=
  ⟨(crosses (l:=L40) (k:=0) (J:=![25,27,0,0,0,0,7,7,25,0,0]) (by decide +kernel)),
   (crosses (l:=L39) (k:=7) (J:=![0,0,24,6,26,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step40 : Bi L40 L41 :=
  ⟨(crosses (l:=L40) (k:=0) (J:=![25,27,0,0,0,0,7,7,25,0,0]) (by decide +kernel)),
   (crosses (l:=L40) (k:=7) (J:=![0,0,22,6,26,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step41 : Bi L41 L42 :=
  ⟨(crosses (l:=L42) (k:=0) (J:=![25,27,0,0,0,0,7,7,27,0,0]) (by decide +kernel)),
   (crosses (l:=L41) (k:=7) (J:=![0,0,22,6,26,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step42 : Bi L42 L43 :=
  ⟨(crosses (l:=L42) (k:=0) (J:=![25,27,0,0,0,0,7,7,27,0,0]) (by decide +kernel)),
   (crosses (l:=L42) (k:=7) (J:=![0,0,22,6,26,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step43 : Bi L43 L44 :=
  ⟨(crosses (l:=L44) (k:=0) (J:=![25,27,0,0,0,0,7,7,11,0,0]) (by decide +kernel)),
   (crosses (l:=L43) (k:=7) (J:=![0,0,22,6,26,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step44 : Bi L44 L45 :=
  ⟨(crosses (l:=L44) (k:=0) (J:=![25,27,0,0,0,0,7,7,11,0,0]) (by decide +kernel)),
   (crosses (l:=L45) (k:=7) (J:=![0,0,22,6,4,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step45 : Bi L45 L46 :=
  ⟨(crosses (l:=L45) (k:=0) (J:=![25,27,0,0,0,0,7,7,11,0,0]) (by decide +kernel)),
   (crosses (l:=L45) (k:=7) (J:=![0,0,22,6,4,28,0,0,0,0,0]) (by decide +kernel))⟩

theorem step46 : Bi L46 L47 :=
  ⟨(crosses (l:=L47) (k:=0) (J:=![25,27,0,0,0,0,7,25,11,0,0]) (by decide +kernel)),
   (crosses (l:=L46) (k:=7) (J:=![0,0,22,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step47 : Bi L47 L48 :=
  ⟨(crosses (l:=L47) (k:=0) (J:=![25,27,0,0,0,0,7,25,11,0,0]) (by decide +kernel)),
   (crosses (l:=L47) (k:=7) (J:=![0,0,23,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step48 : Bi L48 L49 :=
  ⟨(crosses (l:=L48) (k:=0) (J:=![25,27,0,0,0,0,7,27,11,0,0]) (by decide +kernel)),
   (crosses (l:=L48) (k:=7) (J:=![0,0,23,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step49 : Bi L49 L50 :=
  ⟨(crosses (l:=L50) (k:=0) (J:=![25,27,0,0,0,0,7,10,11,0,0]) (by decide +kernel)),
   (crosses (l:=L49) (k:=7) (J:=![0,0,23,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step50 : Bi L50 L51 :=
  ⟨(crosses (l:=L51) (k:=0) (J:=![25,27,0,0,0,0,7,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L50) (k:=7) (J:=![0,0,23,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step51 : Bi L51 L52 :=
  ⟨(crosses (l:=L51) (k:=0) (J:=![25,27,0,0,0,0,7,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L52) (k:=7) (J:=![0,0,1,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step52 : Bi L52 L53 :=
  ⟨(crosses (l:=L52) (k:=0) (J:=![7,27,0,0,0,0,7,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L53) (k:=7) (J:=![0,0,30,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step53 : Bi L53 L54 :=
  ⟨(crosses (l:=L53) (k:=0) (J:=![7,8,0,0,0,0,7,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L53) (k:=7) (J:=![0,0,30,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step54 : Bi L54 L55 :=
  ⟨(crosses (l:=L54) (k:=0) (J:=![7,8,0,0,0,0,8,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L54) (k:=7) (J:=![0,0,30,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step55 : Bi L55 L56 :=
  ⟨(crosses (l:=L56) (k:=0) (J:=![7,8,0,0,0,0,10,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L55) (k:=7) (J:=![0,0,30,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

theorem step56 : Bi L56 L57 :=
  ⟨(crosses (l:=L57) (k:=0) (J:=![7,8,0,0,0,0,10,11,11,0,0]) (by decide +kernel)),
   (crosses (l:=L56) (k:=7) (J:=![0,0,2,6,4,4,0,0,0,0,0]) (by decide +kernel))⟩

end Katznelson.Eleven.Charts
end
