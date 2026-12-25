import V211CopyInitFinal
import V211ChunkR000
import V211ChunkR001
import V211ChunkR002
import V211ChunkR003
import V211ChunkR004
import V211ChunkR005
import V211ChunkR006
import V211ChunkR007
import V211ChunkR008
import V211ChunkR009
import V211ChunkR010
import V211ChunkR011
import V211ChunkR012
import V211ChunkR013
import V211ChunkR014
import V211ChunkR015
import V211ChunkR016
import V211ChunkR017
import V211ChunkR018
import V211ChunkR019
import V211ChunkR020
import V211ChunkR021
import V211ChunkR022
import V211ChunkR023
import V211ChunkR024
import V211ChunkR025
import V211ChunkR026
import V211ChunkR027
import V211ChunkR028
import V211ChunkR029
import V211ChunkR030
import V211ChunkR031
import V211ChunkR032
import V211ChunkR033
import V211ChunkR034
import V211ChunkR035
import V211ChunkR036
import V211ChunkR037
import V211ChunkR038
import V211ChunkR039
import V211ChunkR040
import V211ChunkR041
import V211ChunkR042
import V211ChunkR043
import V211ChunkR044
import V211ChunkR045
import V211ChunkR046
import V211ChunkR047
import V211ChunkR048
import V211ChunkR049
import V211ChunkR050
import V211ChunkR051
import V211ChunkR052
import V211ChunkR053
import V211ChunkR054
import V211ChunkR055
import V211ChunkR056
import V211ChunkR057
import V211ChunkR058
import V211ChunkR059
import V211ChunkR060
import V211ChunkR061
import V211ChunkR062
import V211ChunkR063
import V211ChunkR064
import V211ChunkR065
import V211ChunkR066
import V211ChunkR067
import V211ChunkR068
import V211ChunkR069
import V211ChunkR070
import V211ChunkR071
import V211ChunkR072
import V211ChunkR073
import V211ChunkR074
import V211ChunkR075
import V211ChunkR076
import V211ChunkR077
import V211ChunkR078
import V211ChunkR079
import V211ChunkR080
import V211ChunkR081
import V211ChunkR082
import V211ChunkR083
import V211ChunkR084
import V211ChunkR085
import V211ChunkR086
import V211ChunkR087
import V211ChunkR088
import V211ChunkR089
import V211ChunkR090
import V211ChunkR091
import V211ChunkR092
import V211ChunkR093
import V211ChunkR094
import V211ChunkR095
import V211ChunkR096
import V211ChunkR097
import V211ChunkR098
import V211ChunkR099
import V211ChunkR100
import V211ChunkR101
import V211ChunkR102
import V211ChunkR103
import V211ChunkR104
import V211ChunkR105
import V211ChunkR106
import V211ChunkR107
import V211ChunkR108
import V211ChunkR109
import V211ChunkR110
import V211ChunkR111
import V211ChunkR112
import V211ChunkR113
import V211ChunkR114
import V211ChunkR115
import V211ChunkR116
import V211ChunkR117
import V211ChunkR118
import V211ChunkR119
import V211ChunkR120
import V211ChunkR121
import V211ChunkR122
import V211ChunkR123
import V211ChunkR124
import V211ChunkR125
import V211ChunkR126
import V211ChunkR127
import V211ChunkR128
import V211ChunkR129
import V211ChunkR130
import V211ChunkR131
import V211ChunkR132
import V211ChunkR133
import V211ChunkR134
import V211ChunkB000
import V211ChunkB001
import V211ChunkB002
import V211ChunkB003
import V211ChunkB004
import V211ChunkB005
import V211ChunkB006
import V211ChunkB007
import V211ChunkB008
import V211ChunkB009
import V211ChunkB010
import V211ChunkB011
import V211ChunkB012
import V211ChunkB013
import V211ChunkB014

/-! v211: copy-type joint, initial invariant Inv88 at k=4 (assembly).

Mechanism: Aether-254's copy-type joint; 19-black spiral:
blueprint202609 (attribution required).  `refState` is the 19-black
start run 1345423 steps; `branchState` flips
(-269,-31), (-267,-30), (-268,-28) at t=1200000 and runs 145691
further steps (definitions in V211CopyInitBase).  The 135 reference
and 15 branch 10000-step chunks (V211ChunkR*/V211ChunkB*, kernel
decide) compose to the anchor mask states refFinalM/branchFinalM at
(-284,-19) dir 3; finite mask checks below give the branch/reference
templates, diff containment in y[-32,-21], x[-284,-264] (131 diff
cells) and the D profile profA88.  Hence
`initial_inv88 : Inv88 branchState refState (-284)`, discharging
the initial-invariant premise of V210CopySegment.copy_cycle_conditional.
The segment premises SegPrem88/SegPrem152 remain D; no unconditional
copy-type permanence, minimality, world-first, priority or
complete-originality claim.  No incomplete proofs, no native
evaluation. -/
set_option maxRecDepth 1000000
namespace V211CopyInit
open V69TrackA V209CopyTemplate V210CopySegment

/-! ## Chunk chain composition -/

theorem ref_chain_flip :
    mrun refInitM 1200000 = refFlipM ∧ boundsOK refInitM 1200000 = true := by
  have c0 := checkChunk_spec V211ChunkR000.chunk
  have c1 := checkChunk_spec V211ChunkR001.chunk
  have h1 := compose c0 c1
  have c2 := checkChunk_spec V211ChunkR002.chunk
  have h2 := compose h1 c2
  have c3 := checkChunk_spec V211ChunkR003.chunk
  have h3 := compose h2 c3
  have c4 := checkChunk_spec V211ChunkR004.chunk
  have h4 := compose h3 c4
  have c5 := checkChunk_spec V211ChunkR005.chunk
  have h5 := compose h4 c5
  have c6 := checkChunk_spec V211ChunkR006.chunk
  have h6 := compose h5 c6
  have c7 := checkChunk_spec V211ChunkR007.chunk
  have h7 := compose h6 c7
  have c8 := checkChunk_spec V211ChunkR008.chunk
  have h8 := compose h7 c8
  have c9 := checkChunk_spec V211ChunkR009.chunk
  have h9 := compose h8 c9
  have c10 := checkChunk_spec V211ChunkR010.chunk
  have h10 := compose h9 c10
  have c11 := checkChunk_spec V211ChunkR011.chunk
  have h11 := compose h10 c11
  have c12 := checkChunk_spec V211ChunkR012.chunk
  have h12 := compose h11 c12
  have c13 := checkChunk_spec V211ChunkR013.chunk
  have h13 := compose h12 c13
  have c14 := checkChunk_spec V211ChunkR014.chunk
  have h14 := compose h13 c14
  have c15 := checkChunk_spec V211ChunkR015.chunk
  have h15 := compose h14 c15
  have c16 := checkChunk_spec V211ChunkR016.chunk
  have h16 := compose h15 c16
  have c17 := checkChunk_spec V211ChunkR017.chunk
  have h17 := compose h16 c17
  have c18 := checkChunk_spec V211ChunkR018.chunk
  have h18 := compose h17 c18
  have c19 := checkChunk_spec V211ChunkR019.chunk
  have h19 := compose h18 c19
  have c20 := checkChunk_spec V211ChunkR020.chunk
  have h20 := compose h19 c20
  have c21 := checkChunk_spec V211ChunkR021.chunk
  have h21 := compose h20 c21
  have c22 := checkChunk_spec V211ChunkR022.chunk
  have h22 := compose h21 c22
  have c23 := checkChunk_spec V211ChunkR023.chunk
  have h23 := compose h22 c23
  have c24 := checkChunk_spec V211ChunkR024.chunk
  have h24 := compose h23 c24
  have c25 := checkChunk_spec V211ChunkR025.chunk
  have h25 := compose h24 c25
  have c26 := checkChunk_spec V211ChunkR026.chunk
  have h26 := compose h25 c26
  have c27 := checkChunk_spec V211ChunkR027.chunk
  have h27 := compose h26 c27
  have c28 := checkChunk_spec V211ChunkR028.chunk
  have h28 := compose h27 c28
  have c29 := checkChunk_spec V211ChunkR029.chunk
  have h29 := compose h28 c29
  have c30 := checkChunk_spec V211ChunkR030.chunk
  have h30 := compose h29 c30
  have c31 := checkChunk_spec V211ChunkR031.chunk
  have h31 := compose h30 c31
  have c32 := checkChunk_spec V211ChunkR032.chunk
  have h32 := compose h31 c32
  have c33 := checkChunk_spec V211ChunkR033.chunk
  have h33 := compose h32 c33
  have c34 := checkChunk_spec V211ChunkR034.chunk
  have h34 := compose h33 c34
  have c35 := checkChunk_spec V211ChunkR035.chunk
  have h35 := compose h34 c35
  have c36 := checkChunk_spec V211ChunkR036.chunk
  have h36 := compose h35 c36
  have c37 := checkChunk_spec V211ChunkR037.chunk
  have h37 := compose h36 c37
  have c38 := checkChunk_spec V211ChunkR038.chunk
  have h38 := compose h37 c38
  have c39 := checkChunk_spec V211ChunkR039.chunk
  have h39 := compose h38 c39
  have c40 := checkChunk_spec V211ChunkR040.chunk
  have h40 := compose h39 c40
  have c41 := checkChunk_spec V211ChunkR041.chunk
  have h41 := compose h40 c41
  have c42 := checkChunk_spec V211ChunkR042.chunk
  have h42 := compose h41 c42
  have c43 := checkChunk_spec V211ChunkR043.chunk
  have h43 := compose h42 c43
  have c44 := checkChunk_spec V211ChunkR044.chunk
  have h44 := compose h43 c44
  have c45 := checkChunk_spec V211ChunkR045.chunk
  have h45 := compose h44 c45
  have c46 := checkChunk_spec V211ChunkR046.chunk
  have h46 := compose h45 c46
  have c47 := checkChunk_spec V211ChunkR047.chunk
  have h47 := compose h46 c47
  have c48 := checkChunk_spec V211ChunkR048.chunk
  have h48 := compose h47 c48
  have c49 := checkChunk_spec V211ChunkR049.chunk
  have h49 := compose h48 c49
  have c50 := checkChunk_spec V211ChunkR050.chunk
  have h50 := compose h49 c50
  have c51 := checkChunk_spec V211ChunkR051.chunk
  have h51 := compose h50 c51
  have c52 := checkChunk_spec V211ChunkR052.chunk
  have h52 := compose h51 c52
  have c53 := checkChunk_spec V211ChunkR053.chunk
  have h53 := compose h52 c53
  have c54 := checkChunk_spec V211ChunkR054.chunk
  have h54 := compose h53 c54
  have c55 := checkChunk_spec V211ChunkR055.chunk
  have h55 := compose h54 c55
  have c56 := checkChunk_spec V211ChunkR056.chunk
  have h56 := compose h55 c56
  have c57 := checkChunk_spec V211ChunkR057.chunk
  have h57 := compose h56 c57
  have c58 := checkChunk_spec V211ChunkR058.chunk
  have h58 := compose h57 c58
  have c59 := checkChunk_spec V211ChunkR059.chunk
  have h59 := compose h58 c59
  have c60 := checkChunk_spec V211ChunkR060.chunk
  have h60 := compose h59 c60
  have c61 := checkChunk_spec V211ChunkR061.chunk
  have h61 := compose h60 c61
  have c62 := checkChunk_spec V211ChunkR062.chunk
  have h62 := compose h61 c62
  have c63 := checkChunk_spec V211ChunkR063.chunk
  have h63 := compose h62 c63
  have c64 := checkChunk_spec V211ChunkR064.chunk
  have h64 := compose h63 c64
  have c65 := checkChunk_spec V211ChunkR065.chunk
  have h65 := compose h64 c65
  have c66 := checkChunk_spec V211ChunkR066.chunk
  have h66 := compose h65 c66
  have c67 := checkChunk_spec V211ChunkR067.chunk
  have h67 := compose h66 c67
  have c68 := checkChunk_spec V211ChunkR068.chunk
  have h68 := compose h67 c68
  have c69 := checkChunk_spec V211ChunkR069.chunk
  have h69 := compose h68 c69
  have c70 := checkChunk_spec V211ChunkR070.chunk
  have h70 := compose h69 c70
  have c71 := checkChunk_spec V211ChunkR071.chunk
  have h71 := compose h70 c71
  have c72 := checkChunk_spec V211ChunkR072.chunk
  have h72 := compose h71 c72
  have c73 := checkChunk_spec V211ChunkR073.chunk
  have h73 := compose h72 c73
  have c74 := checkChunk_spec V211ChunkR074.chunk
  have h74 := compose h73 c74
  have c75 := checkChunk_spec V211ChunkR075.chunk
  have h75 := compose h74 c75
  have c76 := checkChunk_spec V211ChunkR076.chunk
  have h76 := compose h75 c76
  have c77 := checkChunk_spec V211ChunkR077.chunk
  have h77 := compose h76 c77
  have c78 := checkChunk_spec V211ChunkR078.chunk
  have h78 := compose h77 c78
  have c79 := checkChunk_spec V211ChunkR079.chunk
  have h79 := compose h78 c79
  have c80 := checkChunk_spec V211ChunkR080.chunk
  have h80 := compose h79 c80
  have c81 := checkChunk_spec V211ChunkR081.chunk
  have h81 := compose h80 c81
  have c82 := checkChunk_spec V211ChunkR082.chunk
  have h82 := compose h81 c82
  have c83 := checkChunk_spec V211ChunkR083.chunk
  have h83 := compose h82 c83
  have c84 := checkChunk_spec V211ChunkR084.chunk
  have h84 := compose h83 c84
  have c85 := checkChunk_spec V211ChunkR085.chunk
  have h85 := compose h84 c85
  have c86 := checkChunk_spec V211ChunkR086.chunk
  have h86 := compose h85 c86
  have c87 := checkChunk_spec V211ChunkR087.chunk
  have h87 := compose h86 c87
  have c88 := checkChunk_spec V211ChunkR088.chunk
  have h88 := compose h87 c88
  have c89 := checkChunk_spec V211ChunkR089.chunk
  have h89 := compose h88 c89
  have c90 := checkChunk_spec V211ChunkR090.chunk
  have h90 := compose h89 c90
  have c91 := checkChunk_spec V211ChunkR091.chunk
  have h91 := compose h90 c91
  have c92 := checkChunk_spec V211ChunkR092.chunk
  have h92 := compose h91 c92
  have c93 := checkChunk_spec V211ChunkR093.chunk
  have h93 := compose h92 c93
  have c94 := checkChunk_spec V211ChunkR094.chunk
  have h94 := compose h93 c94
  have c95 := checkChunk_spec V211ChunkR095.chunk
  have h95 := compose h94 c95
  have c96 := checkChunk_spec V211ChunkR096.chunk
  have h96 := compose h95 c96
  have c97 := checkChunk_spec V211ChunkR097.chunk
  have h97 := compose h96 c97
  have c98 := checkChunk_spec V211ChunkR098.chunk
  have h98 := compose h97 c98
  have c99 := checkChunk_spec V211ChunkR099.chunk
  have h99 := compose h98 c99
  have c100 := checkChunk_spec V211ChunkR100.chunk
  have h100 := compose h99 c100
  have c101 := checkChunk_spec V211ChunkR101.chunk
  have h101 := compose h100 c101
  have c102 := checkChunk_spec V211ChunkR102.chunk
  have h102 := compose h101 c102
  have c103 := checkChunk_spec V211ChunkR103.chunk
  have h103 := compose h102 c103
  have c104 := checkChunk_spec V211ChunkR104.chunk
  have h104 := compose h103 c104
  have c105 := checkChunk_spec V211ChunkR105.chunk
  have h105 := compose h104 c105
  have c106 := checkChunk_spec V211ChunkR106.chunk
  have h106 := compose h105 c106
  have c107 := checkChunk_spec V211ChunkR107.chunk
  have h107 := compose h106 c107
  have c108 := checkChunk_spec V211ChunkR108.chunk
  have h108 := compose h107 c108
  have c109 := checkChunk_spec V211ChunkR109.chunk
  have h109 := compose h108 c109
  have c110 := checkChunk_spec V211ChunkR110.chunk
  have h110 := compose h109 c110
  have c111 := checkChunk_spec V211ChunkR111.chunk
  have h111 := compose h110 c111
  have c112 := checkChunk_spec V211ChunkR112.chunk
  have h112 := compose h111 c112
  have c113 := checkChunk_spec V211ChunkR113.chunk
  have h113 := compose h112 c113
  have c114 := checkChunk_spec V211ChunkR114.chunk
  have h114 := compose h113 c114
  have c115 := checkChunk_spec V211ChunkR115.chunk
  have h115 := compose h114 c115
  have c116 := checkChunk_spec V211ChunkR116.chunk
  have h116 := compose h115 c116
  have c117 := checkChunk_spec V211ChunkR117.chunk
  have h117 := compose h116 c117
  have c118 := checkChunk_spec V211ChunkR118.chunk
  have h118 := compose h117 c118
  have c119 := checkChunk_spec V211ChunkR119.chunk
  have h119 := compose h118 c119
  exact h119

theorem ref_chain :
    mrun refInitM 1345423 = refFinalM ∧ boundsOK refInitM 1345423 = true := by
  have c0 := checkChunk_spec V211ChunkR000.chunk
  have c1 := checkChunk_spec V211ChunkR001.chunk
  have h1 := compose c0 c1
  have c2 := checkChunk_spec V211ChunkR002.chunk
  have h2 := compose h1 c2
  have c3 := checkChunk_spec V211ChunkR003.chunk
  have h3 := compose h2 c3
  have c4 := checkChunk_spec V211ChunkR004.chunk
  have h4 := compose h3 c4
  have c5 := checkChunk_spec V211ChunkR005.chunk
  have h5 := compose h4 c5
  have c6 := checkChunk_spec V211ChunkR006.chunk
  have h6 := compose h5 c6
  have c7 := checkChunk_spec V211ChunkR007.chunk
  have h7 := compose h6 c7
  have c8 := checkChunk_spec V211ChunkR008.chunk
  have h8 := compose h7 c8
  have c9 := checkChunk_spec V211ChunkR009.chunk
  have h9 := compose h8 c9
  have c10 := checkChunk_spec V211ChunkR010.chunk
  have h10 := compose h9 c10
  have c11 := checkChunk_spec V211ChunkR011.chunk
  have h11 := compose h10 c11
  have c12 := checkChunk_spec V211ChunkR012.chunk
  have h12 := compose h11 c12
  have c13 := checkChunk_spec V211ChunkR013.chunk
  have h13 := compose h12 c13
  have c14 := checkChunk_spec V211ChunkR014.chunk
  have h14 := compose h13 c14
  have c15 := checkChunk_spec V211ChunkR015.chunk
  have h15 := compose h14 c15
  have c16 := checkChunk_spec V211ChunkR016.chunk
  have h16 := compose h15 c16
  have c17 := checkChunk_spec V211ChunkR017.chunk
  have h17 := compose h16 c17
  have c18 := checkChunk_spec V211ChunkR018.chunk
  have h18 := compose h17 c18
  have c19 := checkChunk_spec V211ChunkR019.chunk
  have h19 := compose h18 c19
  have c20 := checkChunk_spec V211ChunkR020.chunk
  have h20 := compose h19 c20
  have c21 := checkChunk_spec V211ChunkR021.chunk
  have h21 := compose h20 c21
  have c22 := checkChunk_spec V211ChunkR022.chunk
  have h22 := compose h21 c22
  have c23 := checkChunk_spec V211ChunkR023.chunk
  have h23 := compose h22 c23
  have c24 := checkChunk_spec V211ChunkR024.chunk
  have h24 := compose h23 c24
  have c25 := checkChunk_spec V211ChunkR025.chunk
  have h25 := compose h24 c25
  have c26 := checkChunk_spec V211ChunkR026.chunk
  have h26 := compose h25 c26
  have c27 := checkChunk_spec V211ChunkR027.chunk
  have h27 := compose h26 c27
  have c28 := checkChunk_spec V211ChunkR028.chunk
  have h28 := compose h27 c28
  have c29 := checkChunk_spec V211ChunkR029.chunk
  have h29 := compose h28 c29
  have c30 := checkChunk_spec V211ChunkR030.chunk
  have h30 := compose h29 c30
  have c31 := checkChunk_spec V211ChunkR031.chunk
  have h31 := compose h30 c31
  have c32 := checkChunk_spec V211ChunkR032.chunk
  have h32 := compose h31 c32
  have c33 := checkChunk_spec V211ChunkR033.chunk
  have h33 := compose h32 c33
  have c34 := checkChunk_spec V211ChunkR034.chunk
  have h34 := compose h33 c34
  have c35 := checkChunk_spec V211ChunkR035.chunk
  have h35 := compose h34 c35
  have c36 := checkChunk_spec V211ChunkR036.chunk
  have h36 := compose h35 c36
  have c37 := checkChunk_spec V211ChunkR037.chunk
  have h37 := compose h36 c37
  have c38 := checkChunk_spec V211ChunkR038.chunk
  have h38 := compose h37 c38
  have c39 := checkChunk_spec V211ChunkR039.chunk
  have h39 := compose h38 c39
  have c40 := checkChunk_spec V211ChunkR040.chunk
  have h40 := compose h39 c40
  have c41 := checkChunk_spec V211ChunkR041.chunk
  have h41 := compose h40 c41
  have c42 := checkChunk_spec V211ChunkR042.chunk
  have h42 := compose h41 c42
  have c43 := checkChunk_spec V211ChunkR043.chunk
  have h43 := compose h42 c43
  have c44 := checkChunk_spec V211ChunkR044.chunk
  have h44 := compose h43 c44
  have c45 := checkChunk_spec V211ChunkR045.chunk
  have h45 := compose h44 c45
  have c46 := checkChunk_spec V211ChunkR046.chunk
  have h46 := compose h45 c46
  have c47 := checkChunk_spec V211ChunkR047.chunk
  have h47 := compose h46 c47
  have c48 := checkChunk_spec V211ChunkR048.chunk
  have h48 := compose h47 c48
  have c49 := checkChunk_spec V211ChunkR049.chunk
  have h49 := compose h48 c49
  have c50 := checkChunk_spec V211ChunkR050.chunk
  have h50 := compose h49 c50
  have c51 := checkChunk_spec V211ChunkR051.chunk
  have h51 := compose h50 c51
  have c52 := checkChunk_spec V211ChunkR052.chunk
  have h52 := compose h51 c52
  have c53 := checkChunk_spec V211ChunkR053.chunk
  have h53 := compose h52 c53
  have c54 := checkChunk_spec V211ChunkR054.chunk
  have h54 := compose h53 c54
  have c55 := checkChunk_spec V211ChunkR055.chunk
  have h55 := compose h54 c55
  have c56 := checkChunk_spec V211ChunkR056.chunk
  have h56 := compose h55 c56
  have c57 := checkChunk_spec V211ChunkR057.chunk
  have h57 := compose h56 c57
  have c58 := checkChunk_spec V211ChunkR058.chunk
  have h58 := compose h57 c58
  have c59 := checkChunk_spec V211ChunkR059.chunk
  have h59 := compose h58 c59
  have c60 := checkChunk_spec V211ChunkR060.chunk
  have h60 := compose h59 c60
  have c61 := checkChunk_spec V211ChunkR061.chunk
  have h61 := compose h60 c61
  have c62 := checkChunk_spec V211ChunkR062.chunk
  have h62 := compose h61 c62
  have c63 := checkChunk_spec V211ChunkR063.chunk
  have h63 := compose h62 c63
  have c64 := checkChunk_spec V211ChunkR064.chunk
  have h64 := compose h63 c64
  have c65 := checkChunk_spec V211ChunkR065.chunk
  have h65 := compose h64 c65
  have c66 := checkChunk_spec V211ChunkR066.chunk
  have h66 := compose h65 c66
  have c67 := checkChunk_spec V211ChunkR067.chunk
  have h67 := compose h66 c67
  have c68 := checkChunk_spec V211ChunkR068.chunk
  have h68 := compose h67 c68
  have c69 := checkChunk_spec V211ChunkR069.chunk
  have h69 := compose h68 c69
  have c70 := checkChunk_spec V211ChunkR070.chunk
  have h70 := compose h69 c70
  have c71 := checkChunk_spec V211ChunkR071.chunk
  have h71 := compose h70 c71
  have c72 := checkChunk_spec V211ChunkR072.chunk
  have h72 := compose h71 c72
  have c73 := checkChunk_spec V211ChunkR073.chunk
  have h73 := compose h72 c73
  have c74 := checkChunk_spec V211ChunkR074.chunk
  have h74 := compose h73 c74
  have c75 := checkChunk_spec V211ChunkR075.chunk
  have h75 := compose h74 c75
  have c76 := checkChunk_spec V211ChunkR076.chunk
  have h76 := compose h75 c76
  have c77 := checkChunk_spec V211ChunkR077.chunk
  have h77 := compose h76 c77
  have c78 := checkChunk_spec V211ChunkR078.chunk
  have h78 := compose h77 c78
  have c79 := checkChunk_spec V211ChunkR079.chunk
  have h79 := compose h78 c79
  have c80 := checkChunk_spec V211ChunkR080.chunk
  have h80 := compose h79 c80
  have c81 := checkChunk_spec V211ChunkR081.chunk
  have h81 := compose h80 c81
  have c82 := checkChunk_spec V211ChunkR082.chunk
  have h82 := compose h81 c82
  have c83 := checkChunk_spec V211ChunkR083.chunk
  have h83 := compose h82 c83
  have c84 := checkChunk_spec V211ChunkR084.chunk
  have h84 := compose h83 c84
  have c85 := checkChunk_spec V211ChunkR085.chunk
  have h85 := compose h84 c85
  have c86 := checkChunk_spec V211ChunkR086.chunk
  have h86 := compose h85 c86
  have c87 := checkChunk_spec V211ChunkR087.chunk
  have h87 := compose h86 c87
  have c88 := checkChunk_spec V211ChunkR088.chunk
  have h88 := compose h87 c88
  have c89 := checkChunk_spec V211ChunkR089.chunk
  have h89 := compose h88 c89
  have c90 := checkChunk_spec V211ChunkR090.chunk
  have h90 := compose h89 c90
  have c91 := checkChunk_spec V211ChunkR091.chunk
  have h91 := compose h90 c91
  have c92 := checkChunk_spec V211ChunkR092.chunk
  have h92 := compose h91 c92
  have c93 := checkChunk_spec V211ChunkR093.chunk
  have h93 := compose h92 c93
  have c94 := checkChunk_spec V211ChunkR094.chunk
  have h94 := compose h93 c94
  have c95 := checkChunk_spec V211ChunkR095.chunk
  have h95 := compose h94 c95
  have c96 := checkChunk_spec V211ChunkR096.chunk
  have h96 := compose h95 c96
  have c97 := checkChunk_spec V211ChunkR097.chunk
  have h97 := compose h96 c97
  have c98 := checkChunk_spec V211ChunkR098.chunk
  have h98 := compose h97 c98
  have c99 := checkChunk_spec V211ChunkR099.chunk
  have h99 := compose h98 c99
  have c100 := checkChunk_spec V211ChunkR100.chunk
  have h100 := compose h99 c100
  have c101 := checkChunk_spec V211ChunkR101.chunk
  have h101 := compose h100 c101
  have c102 := checkChunk_spec V211ChunkR102.chunk
  have h102 := compose h101 c102
  have c103 := checkChunk_spec V211ChunkR103.chunk
  have h103 := compose h102 c103
  have c104 := checkChunk_spec V211ChunkR104.chunk
  have h104 := compose h103 c104
  have c105 := checkChunk_spec V211ChunkR105.chunk
  have h105 := compose h104 c105
  have c106 := checkChunk_spec V211ChunkR106.chunk
  have h106 := compose h105 c106
  have c107 := checkChunk_spec V211ChunkR107.chunk
  have h107 := compose h106 c107
  have c108 := checkChunk_spec V211ChunkR108.chunk
  have h108 := compose h107 c108
  have c109 := checkChunk_spec V211ChunkR109.chunk
  have h109 := compose h108 c109
  have c110 := checkChunk_spec V211ChunkR110.chunk
  have h110 := compose h109 c110
  have c111 := checkChunk_spec V211ChunkR111.chunk
  have h111 := compose h110 c111
  have c112 := checkChunk_spec V211ChunkR112.chunk
  have h112 := compose h111 c112
  have c113 := checkChunk_spec V211ChunkR113.chunk
  have h113 := compose h112 c113
  have c114 := checkChunk_spec V211ChunkR114.chunk
  have h114 := compose h113 c114
  have c115 := checkChunk_spec V211ChunkR115.chunk
  have h115 := compose h114 c115
  have c116 := checkChunk_spec V211ChunkR116.chunk
  have h116 := compose h115 c116
  have c117 := checkChunk_spec V211ChunkR117.chunk
  have h117 := compose h116 c117
  have c118 := checkChunk_spec V211ChunkR118.chunk
  have h118 := compose h117 c118
  have c119 := checkChunk_spec V211ChunkR119.chunk
  have h119 := compose h118 c119
  have c120 := checkChunk_spec V211ChunkR120.chunk
  have h120 := compose h119 c120
  have c121 := checkChunk_spec V211ChunkR121.chunk
  have h121 := compose h120 c121
  have c122 := checkChunk_spec V211ChunkR122.chunk
  have h122 := compose h121 c122
  have c123 := checkChunk_spec V211ChunkR123.chunk
  have h123 := compose h122 c123
  have c124 := checkChunk_spec V211ChunkR124.chunk
  have h124 := compose h123 c124
  have c125 := checkChunk_spec V211ChunkR125.chunk
  have h125 := compose h124 c125
  have c126 := checkChunk_spec V211ChunkR126.chunk
  have h126 := compose h125 c126
  have c127 := checkChunk_spec V211ChunkR127.chunk
  have h127 := compose h126 c127
  have c128 := checkChunk_spec V211ChunkR128.chunk
  have h128 := compose h127 c128
  have c129 := checkChunk_spec V211ChunkR129.chunk
  have h129 := compose h128 c129
  have c130 := checkChunk_spec V211ChunkR130.chunk
  have h130 := compose h129 c130
  have c131 := checkChunk_spec V211ChunkR131.chunk
  have h131 := compose h130 c131
  have c132 := checkChunk_spec V211ChunkR132.chunk
  have h132 := compose h131 c132
  have c133 := checkChunk_spec V211ChunkR133.chunk
  have h133 := compose h132 c133
  have c134 := checkChunk_spec V211ChunkR134.chunk
  have h134 := compose h133 c134
  exact h134

theorem branch_chain :
    mrun branchStartM 145691 = branchFinalM ∧
    boundsOK branchStartM 145691 = true := by
  have c0 := checkChunk_spec V211ChunkB000.chunk
  have c1 := checkChunk_spec V211ChunkB001.chunk
  have h1 := compose c0 c1
  have c2 := checkChunk_spec V211ChunkB002.chunk
  have h2 := compose h1 c2
  have c3 := checkChunk_spec V211ChunkB003.chunk
  have h3 := compose h2 c3
  have c4 := checkChunk_spec V211ChunkB004.chunk
  have h4 := compose h3 c4
  have c5 := checkChunk_spec V211ChunkB005.chunk
  have h5 := compose h4 c5
  have c6 := checkChunk_spec V211ChunkB006.chunk
  have h6 := compose h5 c6
  have c7 := checkChunk_spec V211ChunkB007.chunk
  have h7 := compose h6 c7
  have c8 := checkChunk_spec V211ChunkB008.chunk
  have h8 := compose h7 c8
  have c9 := checkChunk_spec V211ChunkB009.chunk
  have h9 := compose h8 c9
  have c10 := checkChunk_spec V211ChunkB010.chunk
  have h10 := compose h9 c10
  have c11 := checkChunk_spec V211ChunkB011.chunk
  have h11 := compose h10 c11
  have c12 := checkChunk_spec V211ChunkB012.chunk
  have h12 := compose h11 c12
  have c13 := checkChunk_spec V211ChunkB013.chunk
  have h13 := compose h12 c13
  have c14 := checkChunk_spec V211ChunkB014.chunk
  have h14 := compose h13 c14
  exact h14

theorem branchStart_eq : branchInitM refFlipM = branchStartM := by
  decide +kernel

theorem refState_eq : refState = decode refFinalM := by
  unfold refState
  rw [← decode_refInitM,
    ← decode_mrun 1345423 refInitM ref_chain.2 (by rfl), ref_chain.1]

theorem branchState_eq : branchState = decode branchFinalM := by
  have hflip : flipState (run initState 1200000) = decode branchStartM := by
    rw [← decode_refInitM,
      ← decode_mrun 1200000 refInitM ref_chain_flip.2 (by rfl),
      ref_chain_flip.1,
      ← decode_branchInitM, branchStart_eq]
  unfold branchState
  rw [hflip, ← decode_mrun 145691 branchStartM branch_chain.2 (by rfl),
    branch_chain.1]

/-! ## Finite anchor checks (decide) -/

theorem branchFinal_pose :
    branchFinalM.x = -284 ∧ branchFinalM.y = -19 ∧ branchFinalM.dir = 3 := by
  decide +kernel

theorem refFinal_pose :
    refFinalM.x = -284 ∧ refFinalM.y = -19 ∧ refFinalM.dir = 3 := by
  decide +kernel

theorem branch_template : ∀ c ∈ foot88,
    (decode branchFinalM).col (-284 + c.1, -19 + c.2) = tpl88.col c := by
  decide +kernel

theorem ref_template : ∀ c ∈ footRef88,
    (decode refFinalM).col (-284 + c.1, -19 + c.2) = tplRef88.col c := by
  decide +kernel

/-- Trace band cells x[-284,-264], y[-32,-21]. -/
def bandCells : List Cell :=
  (List.range 21).flatMap fun i : Nat =>
    (List.range 12).map fun j : Nat => (-284 + (i : Int), -32 + (j : Int))

theorem bandCells_mem_iff {c : Cell} :
    c ∈ bandCells ↔ -284 ≤ c.1 ∧ c.1 ≤ -264 ∧ -32 ≤ c.2 ∧ c.2 ≤ -21 := by
  constructor
  · intro h
    simp only [bandCells, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, j, hj, hji⟩ := h
    have h1 : c.1 = -284 + (i : Int) := by rw [← hji]
    have h2 : c.2 = -32 + (j : Int) := by rw [← hji]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [bandCells, List.mem_flatMap, List.mem_range, List.mem_map]
    have e1 : ((c.1 + 284).toNat : Int) = c.1 + 284 :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2 + 32).toNat : Int) = c.2 + 32 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(c.1 + 284).toNat, by omega, (c.2 + 32).toNat, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)

theorem bandCells_inWin : ∀ c ∈ bandCells, inWin c.1 c.2 := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := bandCells_mem_iff.mp hc
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Profile window cells (absolute): dx[-4,8], dy[-14,0] rel. anchor. -/
def profWindowCells : List Cell :=
  (List.range 13).flatMap fun i : Nat =>
    (List.range 15).map fun j : Nat => (-288 + (i : Int), -33 + (j : Int))

theorem profWindowCells_mem_iff {c : Cell} :
    c ∈ profWindowCells ↔
    -288 ≤ c.1 ∧ c.1 ≤ -276 ∧ -33 ≤ c.2 ∧ c.2 ≤ -19 := by
  constructor
  · intro h
    simp only [profWindowCells, List.mem_flatMap, List.mem_range,
      List.mem_map] at h
    obtain ⟨i, hi, j, hj, hji⟩ := h
    have h1 : c.1 = -288 + (i : Int) := by rw [← hji]
    have h2 : c.2 = -33 + (j : Int) := by rw [← hji]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [profWindowCells, List.mem_flatMap, List.mem_range,
      List.mem_map]
    have e1 : ((c.1 + 288).toNat : Int) = c.1 + 288 :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2 + 33).toNat : Int) = c.2 + 33 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨(c.1 + 288).toNat, by omega, (c.2 + 33).toNat, by omega, ?_⟩
    exact Prod.ext (by omega) (by omega)

theorem profWindowCells_inWin : ∀ c ∈ profWindowCells, inWin c.1 c.2 := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := profWindowCells_mem_iff.mp hc
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- profA88 cells in absolute coordinates. -/
def profCellsAbs : List Cell :=
  profA88.map fun c => (-284 + c.1, -19 + c.2)

theorem profCellsAbs_inWin : ∀ c ∈ profCellsAbs, inWin c.1 c.2 := by
  intro c hc
  have hall : (profCellsAbs.all fun c => decide (inWin c.1 c.2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

/-- The anchor diff mask is supported inside the trace band. -/
theorem diff_band :
    (branchFinalM.mask ^^^ refFinalM.mask) &&& maskOfCells bandCells =
      branchFinalM.mask ^^^ refFinalM.mask := by
  decide +kernel

/-- The anchor diff mask restricted to the profile window is
exactly profA88 (absolute). -/
theorem diff_prof :
    (branchFinalM.mask ^^^ refFinalM.mask) &&&
        maskOfCells profWindowCells =
      maskOfCells profCellsAbs := by
  decide +kernel

theorem diff_bit_of_ne {c : Cell} (hc : inWin c.1 c.2)
    (hne : (decode branchFinalM).col c ≠ (decode refFinalM).col c) :
    (branchFinalM.mask ^^^ refFinalM.mask).testBit (idxOf c.1 c.2) = true := by
  rw [decode_col_inWin _ hc, decode_col_inWin _ hc] at hne
  rw [Nat.testBit_xor]
  cases hb : branchFinalM.mask.testBit (idxOf c.1 c.2) <;>
    cases hr : refFinalM.mask.testBit (idxOf c.1 c.2) <;>
    simp_all

/-! ## Initial invariant -/

/-- Initial Inv88 at k=4, ax=-284: branch state (flip at t=1.2M,
anchor t=1345691) against reference state (t=1345423), all fields
proved.  Segment premises remain D (see header). -/
theorem initial_inv88 : Inv88 branchState refState (-284) := by
  rw [branchState_eq, refState_eq]
  obtain ⟨bx, byy, bd⟩ := branchFinal_pose
  obtain ⟨rx, ry, rd⟩ := refFinal_pose
  refine ⟨?_, ?_, ?_, ?_, by omega, branch_template, ref_template, ?_, ?_⟩
  · show (decode branchFinalM).pos = (-284, -19)
    simp [decode, bx, byy]
  · show (decode refFinalM).pos = (-284, -19)
    simp [decode, rx, ry]
  · show (decode branchFinalM).dir = 3
    simp [decode, bd]
  · show (decode refFinalM).dir = 3
    simp [decode, rd]
  · -- containment
    intro c hne
    by_cases hc : inWin c.1 c.2
    · have hbit := diff_bit_of_ne hc hne
      have hband : (maskOfCells bandCells).testBit (idxOf c.1 c.2) = true := by
        have h : ((branchFinalM.mask ^^^ refFinalM.mask) &&&
            maskOfCells bandCells).testBit (idxOf c.1 c.2) =
            (branchFinalM.mask ^^^ refFinalM.mask).testBit
              (idxOf c.1 c.2) :=
          congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_band
        rw [Nat.testBit_and, hbit] at h
        simpa using h.symm
      rw [mask_testBit_mem hc bandCells_inWin] at hband
      have hmem : c ∈ bandCells := of_decide_eq_true hband
      obtain ⟨h1, h2, h3, h4⟩ := bandCells_mem_iff.mp hmem
      exact ⟨h3, h4, h1, h2⟩
    · exfalso
      apply hne
      have h1 : (decode branchFinalM).col c = false := by simp [decode, hc]
      have h2 : (decode refFinalM).col c = false := by simp [decode, hc]
      rw [h1, h2]
  · -- profile
    intro c h1 h2 h3 h4
    have hcwin : inWin c.1 c.2 := ⟨by omega, by omega, by omega, by omega⟩
    have hcmem : c ∈ profWindowCells :=
      profWindowCells_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
    have hwinbit : (maskOfCells profWindowCells).testBit (idxOf c.1 c.2) =
        true := by
      rw [mask_testBit_mem hcwin profWindowCells_inWin,
        decide_eq_true hcmem]
    have hprofbit : (maskOfCells profCellsAbs).testBit (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 + 19) ∈ profA88) := by
      rw [mask_testBit_mem hcwin profCellsAbs_inWin]
      apply decide_eq_decide.mpr
      simp only [profCellsAbs, List.mem_map]
      constructor
      · rintro ⟨d, hd, hde⟩
        have e1 : -284 + d.1 = c.1 := congrArg Prod.fst hde
        have e2 : -19 + d.2 = c.2 := congrArg Prod.snd hde
        have he : (c.1 - -284, c.2 + 19) = d :=
          Prod.ext (by omega) (by omega)
        rw [he]; exact hd
      · intro hd
        exact ⟨(c.1 - -284, c.2 + 19), hd,
          Prod.ext (by omega) (by omega)⟩
    have hdiffbit : (branchFinalM.mask ^^^ refFinalM.mask).testBit
        (idxOf c.1 c.2) =
        decide ((c.1 - -284, c.2 + 19) ∈ profA88) := by
      have h : ((branchFinalM.mask ^^^ refFinalM.mask) &&&
            maskOfCells profWindowCells).testBit (idxOf c.1 c.2) =
          (maskOfCells profCellsAbs).testBit (idxOf c.1 c.2) :=
        congrArg (fun m => m.testBit (idxOf c.1 c.2)) diff_prof
      rw [Nat.testBit_and, hwinbit, Bool.and_true, hprofbit] at h
      exact h
    constructor
    · intro hne
      have hbit := diff_bit_of_ne hcwin hne
      rw [hdiffbit] at hbit
      exact of_decide_eq_true hbit
    · intro hmem
      intro heq
      have hbit : (branchFinalM.mask ^^^ refFinalM.mask).testBit
          (idxOf c.1 c.2) = false := by
        have hbits : branchFinalM.mask.testBit (idxOf c.1 c.2) =
            refFinalM.mask.testBit (idxOf c.1 c.2) := by
          rw [← decode_col_inWin _ hcwin, ← decode_col_inWin _ hcwin]
          exact heq
        rw [Nat.testBit_xor]
        cases hb : branchFinalM.mask.testBit (idxOf c.1 c.2) <;>
          cases hr : refFinalM.mask.testBit (idxOf c.1 c.2) <;> simp_all
      rw [hdiffbit, decide_eq_true hmem] at hbit
      exact absurd hbit (by decide)

#print axioms initial_inv88
#print axioms ref_chain
#print axioms branch_chain
end V211CopyInit
